import VerifiedTalmud.Catalog
/-! 30b:9–10. The model tracks what one may presume of a haver. A distant source fails the proximity condition regardless of quantity. For a positive minimum, the local stock must cover both that minimum and the amount removed. -/
namespace Talmud.TwoObstaclesToRepairingTheEruv
open Catalog

def paragraph9 : List String := ["וליפרוש", "עלה", "ממקום", "אחר", "לא", "נחשדו", "חבירים", "לתרום", "שלא", "מן", "המוקף"]
def paragraph10 : List String := ["ולפרוש", "עלה", "מיניה", "וביה", "דלית", "בה", "שיעורא"]

def words : List String := paragraph9 ++ paragraph10
abbrev available118 (nearby : Bool) (stock removed minimum : Nat) := nearby = true ∧ minimum ≤ stock - removed

theorem textualCase (s n : Nat) :
    ((words.drop 0).take 4 = ["וליפרוש", "עלה", "ממקום", "אחר"] ∧
     (words.drop 4).take 7 = ["לא", "נחשדו", "חבירים", "לתרום", "שלא", "מן", "המוקף"]) ∧
    (¬ available118 false s 0 n) := by
  refine ⟨by decide, ?_⟩
  simp [available118]

theorem consequence (n s r : Nat) :
    ((words.drop 11).take 7 = ["ולפרוש", "עלה", "מיניה", "וביה", "דלית", "בה", "שיעורא"]) ∧
    (0 < n → (available118 true s r n ↔ n + r ≤ s)) := by
  refine ⟨by decide, ?_⟩
  simp [available118]; omega

end Talmud.TwoObstaclesToRepairingTheEruv
