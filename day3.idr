import System.File
import Data.String
import Data.Vect
import Decidable.Equality

import MyLib

NTuple : (n : Nat) -> Type -> Type
NTuple 0 _ = Void
NTuple 1 _ = Void
NTuple 2 t = (t,t)
NTuple (S (S (S n))) t = Pair t (NTuple (S (S n)) t)

listToNTuple : (l : List t) -> {auto 0 p: LTE 2 (length l)} -> NTuple (length l) t
listToNTuple {p = LTESucc (LTESucc _)} []  impossible
listToNTuple {p = LTESucc (LTESucc _)} [x] impossible
listToNTuple [x,y]   = (x,y)
listToNTuple (x::rest@(_::_::_)) = (x,listToNTuple rest)


listToNTupleMaybe : (n : Nat) -> {auto 0 _: LTE 2 n} -> List t -> Maybe (NTuple n t)
listToNTupleMaybe n l = case decEq (length l) n of
                            Yes Refl => Just (listToNTuple l)
                            No  _    => Nothing

vectToNTuple : (Vect n t)-> {auto 0 p: LTE 2 n} -> NTuple n t
vectToNTuple {p = LTESucc (LTESucc _)} []  impossible
vectToNTuple {p = LTESucc (LTESucc _)} [x] impossible
vectToNTuple [x,y]   = (x,y)
vectToNTuple (x::rest@(_::_::_)) = (x,vectToNTuple rest)

namespace ListToNTuple
    export
    cast : (l : List t) -> {auto 0 p : LTE 2 (length l)} -> NTuple (length l) t
    cast = listToNTuple

namespace VectToNTuple
    export
    cast :  (Vect n t)-> {auto 0 p: LTE 2 n} -> NTuple n t
    cast = vectToNTuple

listToVectMaybe : (n : Nat) -> List t ->  Maybe (Vect n t)
listToVectMaybe n l = case decEq (length l) n of
                        Yes Refl => Just (fromList l)
                        No  _    => Nothing

namespace ChunksOfList
    export
    chunksOf : ( n : Nat ) -> {auto 0 p : LTE 1 n } -> List t -> List (List t)
    chunksOf n [] = []
    chunksOf n l  = (take n l) :: chunksOf n (drop n l)

namespace ChunksOfVect
    export
    chunksOf : ( n : Nat )  -> {auto 0 _ : LTE 1 n } -> List t -> List (Vect n t)
    chunksOf n = (mapMaybe (listToVectMaybe n)) . (ChunksOfList.chunksOf n)

namespace ChunksOfNTuple
    export
    chunksOf : ( n : Nat )  -> {auto 0 q : LTE 2 n } -> List t -> List (NTuple n t)
    chunksOf n = (mapMaybe (listToNTupleMaybe n)) . (ChunksOfList.chunksOf n {p = lteSuccLeft q})

parseLine : String -> List Int
parseLine = (map parsePositiveCrash) . words

parseInput : String -> List (List Int)
parseInput = (map parseLine) . lines

isValidTriangle : (Int, Int, Int) -> Bool
isValidTriangle (l1,l2,l3) = case (l1<=l2, l1<=l3, l2<=l3) of
                                  (False , _     , _     ) => isValidTriangle (l2,l1,l3)
                                  (_     , False , _     ) => isValidTriangle (l3,l2,l1)
                                  (_     , _     , False ) => isValidTriangle (l1,l3,l2)
                                  _                        => l3 < (l1 + l2)

main : IO ()
main = do
    res <- readFile "day3_input.txt"    
    case res of
        Right cts => do
                      let parsedInput = parseInput cts
                      let parsedInputTripples = map (listToNTupleMaybe 3) $ parsedInput
                      case (Nothing `elem` parsedInputTripples) of
                        True  => putStrLn "Parse error"
                        False => do 
                                  let parsedInputTripplesJust = catMaybes parsedInputTripples
                                  putStrLn $ show $ count id $ map isValidTriangle parsedInputTripplesJust                      
                                  putStrLn $ show $ count id $ map isValidTriangle $ chunksOf 3 $ concat $ transpose parsedInput
        Left err  => putStrLn $ show $ err