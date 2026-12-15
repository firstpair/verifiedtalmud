import VerifiedTalmud.Catalog
/-! 8b:6–7. Treat hot and cold as labels for the two views. The anonymous distribution leaves both assignments available. For the permitted case, assume the status changes at completion and the relevant absorption occurs then. -/
namespace Talmud.TimingOfAbsorptionAndPermittedStatus
open Catalog

def paragraph6 : List String := ["סכין", "טריפה", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "בחמין", "וחד", "אמר", "בצונן", "והלכתא", "אפילו", "בצונן", "ואי", "איכא", "בליתא", "דפרסא", "למיכפריה", "לא", "צריך"]
def paragraph7 : List String := ["ולמאן", "דאמר", "בחמין", "מ\"ט", "משום", "דקא", "בלעה", "איסורא", "דהיתירא", "נמי", "בלעה", "אבר", "מן", "החי", "אימת", "בלעה", "לכי", "חיימא", "אימת", "קא", "חיימא", "לכי", "גמרה", "שחיטה", "ההיא", "שעתא", "היתירא", "הוה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev conflicting (firstHot secondHot : Bool) := firstHot ≠ secondHot
abbrev priorStatus (absorb finish : Nat) := absorb < finish

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 4).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 2).take 11 = ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "בחמין", "וחד", "אמר", "בצונן"]) ∧
    (conflicting a (!a) ∧ conflicting (!a) a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a f : Nat) :
    (inPassage «rav-aha» = true ∧
     (words.drop 37).take 4 = ["אימת", "בלעה", "לכי", "חיימא"] ∧
     (words.drop 44).take 7 = ["לכי", "גמרה", "שחיטה", "ההיא", "שעתא", "היתירא", "הוה:"]) ∧
    (a = f → ¬ priorStatus a f) := by
  refine ⟨by decide, ?_⟩
  unfold priorStatus; omega

end Talmud.TimingOfAbsorptionAndPermittedStatus
