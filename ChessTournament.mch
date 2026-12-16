/* ChessTournament
 * Author: Isum Perera
 * Creation date: 11/7/2026
 */
MACHINE
    ChessTournament
SETS
    //12 players in the tournement
    PLAYERS = {Alice, Bob, Christine, Dennis, Eloise, Frank, Gabrielle, Hugo, Ida, John, Kate, Louis};
    //Represent 3 teams
    TEAMS = {red, blue, green};
    //Represent the life cycle stages in the tournament
    PHASE = {teamSelection, matchSetup, gamePlay};
    //Error messages and status of operations
    REPORT = {
        success,
        teamsCompleted,
        error_WrongPhase,
        error_TeamAlreadyFilled,
        error_InvalidPlayerCount,
        error_PlayerAlreadyAssigned,
        error_PlayersSameTeam,
        error_MatchAlreadyExists,
        error_PlayerMaxMatches,
        error_TeamPairMaxMatches,
        error_NoMatchesToUndo,
        error_IncompleteSchedule,
        error_NoScheduledGames,
        error_GamesRemaining
    }

//Map each player skill Level
CONSTANTS skillLevel
    
PROPERTIES
    //Define the strengths from 1 to 12
    skillLevel : PLAYERS >-> 1..12 &
    skillLevel = {
        Alice |-> 1, Bob |-> 2, Christine |-> 3, Dennis |-> 4,
        Eloise |-> 5, Frank |-> 6, Gabrielle |-> 7, Hugo |-> 8,
        Ida |-> 9, John |-> 10, Kate |-> 11, Louis |-> 12
    }  
//Defining the variables
VARIABLES 
    currentPhase, //Represent the active stage
    teamMembers,  //Represent the assigned players
    matchSchedule, //Represent order the scheduled player pairs
    playerScore,   //Represent each individual player scores
    teamScore     //Represent score of the each team

INVARIANT
    //Type invarient for current tournement
    currentPhase : PHASE &
    
    //Make subset of PLAYERS of maximum 4 members per team 
    teamMembers : TEAMS --> POW(PLAYERS) &
    !(tt).(tt : TEAMS => card(teamMembers(tt)) <= 4) &
    
    //Assign one player to one team
    !(t1, t2).(t1 : TEAMS & t2 : TEAMS & t1 /= t2 => teamMembers(t1) /\ teamMembers(t2) = {}) &
    
    //Sequence of distinct player pairs 
    matchSchedule : iseq(PLAYERS * PLAYERS) &
    
    //Each match is between players from different teams 
    !(xx).(xx : dom(matchSchedule) => 
        #(t1, t2).(t1 : TEAMS & t2 : TEAMS & t1 /= t2 & 
            prj1(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t1) &
            prj2(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t2))) &
            
    //Scores for players and teams
    playerScore : PLAYERS --> NAT &
    teamScore : TEAMS --> NAT
//Parallel initialisation setting
INITIALISATION
    currentPhase := teamSelection ||
    teamMembers := {red |-> {}, blue |-> {}, green |-> {}} ||
    matchSchedule := [] ||
    playerScore := PLAYERS * {0} ||
    teamScore := TEAMS * {0}

OPERATIONS

    //Assigns 4 players to a team
    report <-- setPlayers(team, members) =
    PRE
        team : TEAMS &
        members : POW(PLAYERS)
    THEN
        //State should be teamSelection
        IF currentPhase /= teamSelection THEN
            report := error_WrongPhase
        //Check whether target team be empty
        ELSIF teamMembers(team) /= {} THEN
            report := error_TeamAlreadyFilled
        //Check for the 4 players
        ELSIF card(members) /= 4 THEN
            report := error_InvalidPlayerCount
        //Check for the players already assigned or not
        ELSIF members /\ (teamMembers(red) \/ teamMembers(blue) \/ teamMembers(green)) /= {} THEN
            report := error_PlayerAlreadyAssigned
        ELSE
            //Check whether one team is already filled
            IF card({tt | tt : TEAMS & teamMembers(tt) /= {}}) = 1 THEN
                //Select the remaining empty teams
                ANY thirdTeam, remainingPlayers WHERE 
                    thirdTeam : TEAMS & 
                    thirdTeam /= team & 
                    teamMembers(thirdTeam) = {} &
                    remainingPlayers = PLAYERS - (teamMembers(red) \/ teamMembers(blue) \/ teamMembers(green) \/ members)
                THEN
                    //Populate the remaining teams and change the current phase
                    teamMembers := teamMembers <+ {team |-> members, thirdTeam |-> remainingPlayers} ||
                    currentPhase := matchSetup ||
                    report := teamsCompleted
                END
            ELSE
                //Update team members after first team populating
                teamMembers(team) := members ||
                report := success
            END
        END
    END;

    //Schedules a match between two players     
    report <-- setupMatch(players) =
    PRE
        players : POW(PLAYERS)
    THEN
        //Check if the phase is matchSetup
        IF currentPhase /= matchSetup THEN
            report := error_WrongPhase
        //Checking the input players in the teams
        ELSIF card(players) /= 2 THEN
            report := error_InvalidPlayerCount
        ELSE
            //Extract two players from the input set
            ANY p1, p2 WHERE 
                p1 : PLAYERS & p2 : PLAYERS & p1 /= p2 & players = {p1, p2}
            THEN
                //Check if the players are from different teams
                IF #(tt).(tt : TEAMS & p1 : teamMembers(tt) & p2 : teamMembers(tt)) THEN
                    report := error_PlayersSameTeam
                //Check the if the match been already scheduled
                ELSIF (p1 |-> p2) : ran(matchSchedule) or (p2 |-> p1) : ran(matchSchedule) THEN
                    report := error_MatchAlreadyExists
                //p1 or p2 doesnot have already have 6 matches
                ELSIF card({xx | xx : dom(matchSchedule) & (prj1(PLAYERS, PLAYERS)(matchSchedule(xx)) = p1 or prj2(PLAYERS, PLAYERS)(matchSchedule(xx)) = p1)}) >= 6 or
                      card({xx | xx : dom(matchSchedule) & (prj1(PLAYERS, PLAYERS)(matchSchedule(xx)) = p2 or prj2(PLAYERS, PLAYERS)(matchSchedule(xx)) = p2)}) >= 6 THEN
                    report := error_PlayerMaxMatches
                //Matches between 2 teams doesnot exceed 12
                ELSIF #(t1, t2).(t1 : TEAMS & t2 : TEAMS & t1 /= t2 & p1 : teamMembers(t1) & p2 : teamMembers(t2) &
                        card({xx | xx : dom(matchSchedule) & 
                            ((prj1(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t1) & prj2(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t2)) or
                             (prj1(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t2) & prj2(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t1)))}) >= 12) THEN
                    report := error_TeamPairMaxMatches
                ELSE
                    //Add a new player pair to the schedule
                    matchSchedule := matchSchedule <- (p1 |-> p2) ||
                    report := success
                END
            END
        END
    END;
   
    //Removes most recently scheduled match.
    report <-- undo =
    BEGIN
        //Make undo only in matchSetup phase
        IF currentPhase /= matchSetup THEN
            report := error_WrongPhase
        //matchSchedule to should have atleast one to continue undo
        ELSIF matchSchedule = [] THEN
            report := error_NoMatchesToUndo
        ELSE
            //Remove the last element of sequence
            matchSchedule := front(matchSchedule) ||
            report := success
        END
    END;
    
  
    //Moves from matchSetup to gamePlay phase 
    report <-- proceed =
    BEGIN
        //Check if the phase is matchSetup
        IF currentPhase /= matchSetup THEN
            report := error_WrongPhase
        //Every player should have 6 matches and every team pair should have 12 matches
        ELSIF !(pp).(pp : PLAYERS => card({xx | xx : dom(matchSchedule) & (prj1(PLAYERS, PLAYERS)(matchSchedule(xx)) = pp or prj2(PLAYERS, PLAYERS)(matchSchedule(xx)) = pp)}) = 6) &
              !(t1, t2).(t1 : TEAMS & t2 : TEAMS & t1 /= t2 => 
                  card({xx | xx : dom(matchSchedule) & 
                      ((prj1(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t1) & prj2(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t2)) or
                       (prj1(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t2) & prj2(PLAYERS, PLAYERS)(matchSchedule(xx)) : teamMembers(t1)))}) = 12) THEN
            //Pass to gamePlay phase
            currentPhase := gamePlay ||
            report := success
        ELSE
            report := error_IncompleteSchedule
        END
    END;
    
    //Plays the first scheduled game and Stronger player wins
    report <-- nextGame =
    BEGIN
        //Check if the phase is gamePlay
        IF currentPhase /= gamePlay THEN
            report := error_WrongPhase
        //Match schedule should contain atleast one scheduled game
        ELSIF matchSchedule = [] THEN
            report := error_NoScheduledGames
        ELSE
            //Extract players from queue to display the winner and winning team
            ANY p1, p2, winner, winnerTeam WHERE
                p1 : PLAYERS &
                p2 : PLAYERS &
                winner : PLAYERS &
                winnerTeam : TEAMS &
                p1 = prj1(PLAYERS, PLAYERS)(first(matchSchedule)) &
                p2 = prj2(PLAYERS, PLAYERS)(first(matchSchedule)) &
                ((skillLevel(p1) < skillLevel(p2) & winner = p1) or 
                 (skillLevel(p1) >= skillLevel(p2) & winner = p2)) &
                winner : teamMembers(winnerTeam)
            THEN
                //Update player score, team score, remove the finished players from front
                playerScore(winner) := playerScore(winner) + 1 ||
                teamScore(winnerTeam) := teamScore(winnerTeam) + 1 ||
                matchSchedule := tail(matchSchedule) ||
                report := success
            END
        END
    END;
    
    //Restart the tournament to teamSelection phase
    report <-- restart =
    BEGIN
        //Check the phase is gamePlay
        IF currentPhase /= gamePlay THEN
            report := error_WrongPhase
        //All scheduled matches have to be played
        ELSIF matchSchedule /= [] THEN
            report := error_GamesRemaining
        ELSE
            //Make all the variables to initial stage
            currentPhase := teamSelection ||
            teamMembers := {red |-> {}, blue |-> {}, green |-> {}} ||
            matchSchedule := [] ||
            playerScore := PLAYERS * {0} ||
            teamScore := TEAMS * {0} ||
            report := success
        END
    END;
    
    //Current scores for players in the team
    scores <-- playerScores(team) =
    PRE
        team : TEAMS
    THEN
        scores := (teamMembers(team) <| playerScore)
    END
END
