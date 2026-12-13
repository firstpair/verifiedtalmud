import VerifiedTalmud.Catalog
/-! 8b:10. The objection about relying on order when a single water vessel serves both uses. -/
namespace Talmud.TwoWaterVessels
open Catalog

def words : List String := ["וא\"ר", "יהודה", "אמר", "רב", "הטבח", "צריך", "שני", "כלים", "של", "מים", "אחד", "שמדיח", "בו", "בשר", "ואחד", "שמדיח", "בו", "חלבים", "וניתקן", "ליה", "חדא", "ונדיח", "בו", "בשר", "והדר", "נדיח", "בו", "חלבים", "גזירה", "שמא", "ידיח", "חלבים", "ואח\"כ", "בשר", "השתא", "נמי", "מיחלפי", "ליה", "כיון", "דאצרכיניה", "תרתי", "אית", "ליה", "היכרא"]

inductive Use where | meat | fat deriving DecidableEq
def shares (vessel : Use → Nat) := vessel .meat = vessel .fat

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["אמר", "רב", "הטבח"]) else
  false

theorem shared (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 10 = ["וניתקן", "ליה", "חדא", "ונדיח", "בו", "בשר", "והדר", "נדיח", "בו", "חלבים"] ∧
     (words.drop 28).take 6 = ["גזירה", "שמא", "ידיח", "חלבים", "ואח\"כ", "בשר"]) ∧
    (shares (fun _ => n)) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem distinct  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 5 = ["צריך", "שני", "כלים", "של", "מים"] ∧
     (words.drop 38).take 6 = ["כיון", "דאצרכיניה", "תרתי", "אית", "ליה", "היכרא"]) ∧
    (∃ v : Use → Nat, ¬ shares v ∧ ∀ u, v u ≤ 1) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun u => if u = .meat then 0 else 1, ?_, ?_⟩
  · simp [shares]
  · intro u; cases u <;> decide

end Talmud.TwoWaterVessels
