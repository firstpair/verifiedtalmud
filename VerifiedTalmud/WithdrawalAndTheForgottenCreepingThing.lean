import VerifiedTalmud.Catalog
/-! 14b:4–5. The flags mark her saying “I became impure” during intercourse and his withdrawing immediately; his withdrawal gives pleasure like his entry, so he is liable. Forgot: 1 the creeping thing (the impurity), 2 the Temple. Rabbi Eliezer: liable for forgetting the creeping thing, not for forgetting the Temple. -/
namespace Talmud.WithdrawalAndTheForgottenCreepingThing
open Catalog

def paragraph4 : List String := ["ואיזו", "היא", "מצות", "עשה", "שבנדה", "שחייבין", "עליה", "היה", "משמש", "עם", "הטהורה", "ואמרה", "לו", "נטמאתי", "ופירש", "מיד", "חייב", "מפני", "שיציאתו", "הנאה", "לו", "כביאתו:"]
def paragraph5 : List String := ["רבי", "אליעזר", "אומר", "השרץ", "ונעלם", "ממנו", "על", "העלם", "שרץ", "חייב", "ואינו", "חייב", "על", "העלם", "מקדש"]

def words : List String := paragraph4 ++ paragraph5
abbrev liableNiddah (toldImpure withdrewAtOnce : Bool) : Bool := toldImpure && withdrewAtOnce
abbrev liableFor (eliezer : Bool) (forgot : Nat) : Bool := if eliezer then forgot == 1 else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (t w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 10 = ["היה", "משמש", "עם", "הטהורה", "ואמרה", "לו", "נטמאתי", "ופירש", "מיד", "חייב"]) ∧
    (liableNiddah t w = true ↔ (t = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 12 = ["השרץ", "ונעלם", "ממנו", "על", "העלם", "שרץ", "חייב", "ואינו", "חייב", "על", "העלם", "מקדש"]) ∧
    (liableFor true 1 = true ∧ liableFor true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithdrawalAndTheForgottenCreepingThing
