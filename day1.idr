import Data.String
import Data.List
import Data.List1
import Data.Vect

import MyLib

parseLen : String -> Int
parseLen lenStr = case (Data.String.parsePositive lenStr) of
                     Just n  => n
                     Nothing => assert_total $ idris_crash "no parse"

data TurnDir = L | R

strToTurnDir : String -> TurnDir
strToTurnDir "L" = L
strToTurnDir "R" = R
strToTurnDir _   = assert_total $ idris_crash "no parse"

parseStep : String -> (TurnDir,Int)
parseStep stepStr = (strToTurnDir $ substr 0 1 stepStr, parseLen $ substr 1 (length stepStr) stepStr)

parseInput : String -> List (TurnDir,Int)
parseInput cts = map parseStep $ forget $ Data.String.split (==',') $ trimSpaces cts

data Dir = N | E | W | S

Show Dir where
    show N = "N"
    show E = "E"
    show S = "S"
    show W = "W"

turn : Dir -> TurnDir -> Dir
turn N R = E
turn E R = S
turn S R = W
turn W R = N
turn N L = W
turn E L = N
turn S L = E
turn W L = S
turn _  _  = assert_total $ idris_crash "no parse"

dirToIncr : Dir -> (Int,Int)
dirToIncr N = (  0, -1 )
dirToIncr E = (  1,  0 )
dirToIncr S = (  0,  1 )
dirToIncr W = ( -1,  0 )

interface TwoD a where
    flipXY  : a->a
    mirrorX : a->a
    mirrorY :a->a
    mirrorY = flipXY . mirrorX . flipXY

record Pos where
    constructor MkPos
    x : Int
    y : Int

TwoD Pos where
    flipXY  (MkPos x y) = MkPos    y x    
    mirrorX (MkPos x y) = MkPos (-x) y

normL1 : Pos -> Int
normL1 (MkPos x y) = (abs x) + (abs y)

Show Pos where
    show (MkPos x y) = "(\{show x},\{show y})"

record PosDir where
    constructor MkPosDir
    dir : Dir
    pos : Pos

Show PosDir where
    show (MkPosDir dir pos) = "PosDir \{show dir} \{show pos}"

takeStep : PosDir -> (TurnDir,Int) -> PosDir
takeStep (MkPosDir currDir pos) (turnDir,len)
    = let nextDir = turn currDir turnDir
          (dx,dy) = dirToIncr nextDir
       in MkPosDir nextDir (MkPos (pos.x+dx*len) (pos.y+dy*len))

pathFromInput : String -> List1 PosDir
pathFromInput inp = let steps = parseInput inp
                        initPos = MkPosDir N (MkPos 0 0)
                     in scanl takeStep initPos steps

-- Solution of first part
distToEnd : String -> Int
distToEnd inp = let path = pathFromInput inp                        
                 in normL1 (last path).pos

record Line where
    constructor MkLine
    from : Pos
    to : Pos

Show Line where
    show (MkLine from to) = "Line \{show from} -> \{show to}"

TwoD Line where
    flipXY  (MkLine from to) = MkLine (flipXY from) (flipXY to)
    mirrorX (MkLine from to) = MkLine (mirrorX from) (mirrorX to)

isHorizontal : Line -> Bool
isHorizontal (MkLine from to) = from.y==to.y

isVertical : Line -> Bool
isVertical = isHorizontal . flipXY

isStraight : Line -> Bool
isStraight l = (isHorizontal l) || (isVertical l)

minimum1 : Ord a => List1 a -> a
minimum1 = foldr1 min

minimum' : Ord a => List a -> Maybe a
{--
minimum' [] = Nothing
minimum' (x::xs)  = Just $ minimum1 (x:::xs)
--}
minimum' l = minimum1 <$> fromList l



-- First place l2 intersects l1
lineFirstIntersection : Line -> Line -> Maybe Pos
lineFirstIntersection l1 l2 = case the
                                   (Bool         , Bool          , Bool          , Bool              , Bool              , Bool              )
                                   (isStraight l1, isStraight l2, isHorizontal l1, l1.from.x<=l1.to.x, isVertical l2     , l2.from.y<=l2.to.y) of
                                   (False        , _            , _              , _                 , _                 , _                 ) => assert_total $ idris_crash "l1 not straight"
                                   (_            , False        , _              , _                 , _                 , _                 ) => assert_total $ idris_crash "l2 not straight"
                                   (_            , _            , False          , _                 , _                 , _                 ) => flipXY  <$> lineFirstIntersection (flipXY l1) (flipXY l2)
                                   (_            , _            , _              , False             , _                 , _                 ) => mirrorX <$> lineFirstIntersection (mirrorX l1) (mirrorX l2)
                                   (_            , _            , _              , _                 , False             , _                 ) => if l1.from.y/=l2.from.y
                                                                                                                                                  then Nothing
                                                                                                                                                  else let cands = filter (inRange (l1.from.x+1) l1.to.x) [l2.from.x+1,l2.to.x]
                                                                                                                                                        in case (minimum' cands) of
                                                                                                                                                            Just x => Just $ MkPos x l1.from.y
                                                                                                                                                            Nothing => Nothing
                                   (_            , _            , _              , _                 , _                 , False             ) => mirrorY <$> lineFirstIntersection (mirrorY l1) (mirrorY l2)
                                   (_            , _            , _              , _                 , _                 , _                 ) => if (inRange (l2.from.y+1) l2.to.y l1.from.y) &&
                                                                                                                                                     (inRange (l1.from.x+1) l1.to.x l2.from.x)
                                                                                                                                                  then Just (MkPos l2.from.x l1.from.y)
                                                                                                                                                  else Nothing

firstRevisit : List Line -> Maybe Pos
firstRevisit lines = firstPairwiseJust lineFirstIntersection lines

-- Solution of second part
distToFirstRevisit : String -> Maybe Int
distToFirstRevisit inp = let path = [ x.pos | x <- pathFromInput inp ]
                             pathLines = zipWith (\from,to => MkLine from to) (forget path) (tail path)
                          in normL1 <$> (firstRevisit pathLines)

testInput1 = "R2, L3"
testInput2 = "R2, R2, R2"
testInput3 = "R5, L5, R5, R3"
testInput4 = "R8, R4, R4, R8"
input1 = "R3, L5, R2, L2, R1, L3, R1, R3, L4, R3, L1, L1, R1, L3, R2, L3, L2, R1, R1, L1, R4, L1, L4, R3, L2, L2, R1, L1, R5, R4, R2, L5, L2, R5, R5, L2, R3, R1, R1, L3, R1, L4, L4, L190, L5, L2, R4, L5, R4, R5, L4, R1, R2, L5, R50, L2, R1, R73, R1, L2, R191, R2, L4, R1, L5, L5, R5, L3, L5, L4, R4, R5, L4, R4, R4, R5, L2, L5, R3, L4, L4, L5, R2, R2, R2, R4, L3, R4, R5, L3, R5, L2, R3, L1, R2, R2, L3, L1, R5, L3, L5, R2, R4, R1, L1, L5, R3, R2, L3, L4, L5, L1, R3, L5, L2, R2, L3, L4, L1, R1, R4, R2, R2, R4, R2, R2, L3, L3, L4, R4, L4, L4, R1, L4, L4, R1, L2, R5, R2, R3, R3, L2, L5, R3, L3, R5, L2, R3, R2, L4, L3, L1, R2, L2, L3, L5, R3, L1, L3, L4, L3"

main : IO ()
main = do
    putStrLn $ show $ distToEnd testInput1
    putStrLn $ show $ distToEnd testInput2
    putStrLn $ show $ distToEnd testInput3
    putStrLn $ show $ distToEnd input1
    putStrLn $ show $ distToFirstRevisit testInput4
    putStrLn $ show $ distToFirstRevisit input1
