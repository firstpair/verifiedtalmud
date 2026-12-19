import VerifiedTalmud.Catalog
/-! 40a:7–8. Asked. Not even their portion. -/
namespace Talmud.NotBakedChametz
open Catalog

def paragraph7 : List String := ["אלא", "רצה", "מצה", "אוכלה", "רצה", "חמץ", "אוכלה"]
def paragraph8 : List String := ["והכתיב", "(ויקרא", "ו,", "י)", "לא", "תאפה", "חמץ", "חלקם", "ואמר", "ריש", "לקיש", "ואפילו", "חלקם", "לא", "תאפה", "חמץ", "אלא", "רצה", "מצה", "אוכלה", "רצה", "חלוט", "אוכלה"]

def words : List String := paragraph7 ++ paragraph8
abbrev chametz4796 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 6 = ["רצה", "מצה", "אוכלה", "רצה", "חמץ", "אוכלה"]) ∧
    (chametz4796 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 8 = ["ואמר", "ריש", "לקיש", "ואפילו", "חלקם", "לא", "תאפה", "חמץ"]) ∧
    (chametz4796 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotBakedChametz
