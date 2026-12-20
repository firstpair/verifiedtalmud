import VerifiedTalmud.Catalog
/-! 73a:12, 73a:13–14. Test two proposed restrictive readings. Each example possesses just one of the two distinctive features in the argument, so each is sensitive to its own inclusion. Model the proposed limitation to either distinctive feature. Within the class at issue, the new general clause changes precisely the remaining cases with neither feature. -/
namespace Talmud.WhyListThreeCasesOfRescue
open Catalog

def paragraph12 : List String := ["כל", "הני", "למה", "לי", "צריכי", "דאי", "כתב", "רחמנא", "נער", "משום", "דלאו", "אורחיה", "אבל", "נערה", "דאורחה", "אימא", "לא"]
def paragraph13 : List String := ["ואי", "כתב", "רחמנא", "נערה", "משום", "דקא", "פגים", "לה", "אבל", "נער", "דלא", "קא", "פגים", "ליה", "אימא", "לא"]
def paragraph14 : List String := ["ואי", "כתב", "רחמנא", "הני"]
def context73ap11 : List String := ["מנה\"מ", "אמר", "קרא", "(דברים", "כב,", "כו)", "ולנערה", "לא", "תעשה", "דבר", "אין", "לנערה", "חטא", "מות", "נער", "זה", "זכור", "נערה", "זו", "נערה", "המאורסה", "חטא", "אלו", "חייבי", "כריתות", "מות", "אלו", "חייבי", "מיתות", "ב\"ד"]
def context73bp1 : List String := ["משום", "דהאי", "לאו", "אורחיה", "הוא", "והא", "קא", "פגים", "לה", "אבל", "שאר", "עריות", "דאורחייהו", "ולא", "נפיש", "פיגמייהו", "אימא", "לא", "כתב", "רחמנא", "חטא"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14

def byExamples (first second unusual severe : Bool) :=
  (first && unusual) || (second && severe)

theorem twoDirections (a b : Bool) :
    ((context73ap11.drop 14).take 7 = ["נער", "זה", "זכור", "נערה", "זו", "נערה", "המאורסה"] ∧
     (words.drop 0).take 5 = ["כל", "הני", "למה", "לי", "צריכי"] ∧
     (words.drop 9).take 3 = ["משום", "דלאו", "אורחיה"]) ∧
    ((byExamples a b true false, byExamples a b false true) = (a,b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem thirdWitness (u s : Bool) :
    ((context73ap11.drop 14).take 7 = ["נער", "זה", "זכור", "נערה", "זו", "נערה", "המאורסה"] ∧
     (context73bp1.drop 9).take 12 = ["אבל", "שאר", "עריות", "דאורחייהו", "ולא", "נפיש", "פיגמייהו", "אימא", "לא", "כתב", "רחמנא", "חטא"] ∧
     (words.drop 21).take 4 = ["משום", "דקא", "פגים", "לה"] ∧
     (words.drop 33).take 4 = ["ואי", "כתב", "רחמנא", "הני"]) ∧
    (byExamples true true u s ≠ true ↔ u = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases s <;> decide

end Talmud.WhyListThreeCasesOfRescue
