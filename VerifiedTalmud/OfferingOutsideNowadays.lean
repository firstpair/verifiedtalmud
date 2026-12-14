import VerifiedTalmud.Catalog
/-! 107b:18–19. A true argument means the first sanctification holds for the future. Rabbi Yoḥanan affirms it and Reish Lakish denies it. The flag is whether the first sanctification holds for the future. -/
namespace Talmud.OfferingOutsideNowadays
open Catalog

def paragraph18 : List String := ["איתמר", "המעלה", "בזמן", "הזה", "ר'", "יוחנן", "אמר", "חייב", "ריש", "לקיש", "אמר", "פטור"]
def paragraph19 : List String := ["ר'", "יוחנן", "אמר", "חייב", "קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא", "ריש", "לקיש", "אמר", "פטור", "קדושה", "ראשונה", "קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבא"]

def words : List String := paragraph18 ++ paragraph19
abbrev liable (sanctityEndures : Bool) := sanctityEndures

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["יוחנן", "אמר", "חייב"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 4 = ["ריש", "לקיש", "אמר", "פטור"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 3 = ["המעלה", "בזמן", "הזה"]) ∧
    (liable true = true ∧ liable false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 29).take 6 = ["קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבא"]) ∧
    (liable s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OfferingOutsideNowadays
