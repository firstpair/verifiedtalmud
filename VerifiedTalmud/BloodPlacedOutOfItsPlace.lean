import VerifiedTalmud.Catalog
/-! 27a:10. First flag: the blood was placed in its proper place; second: Rabbi Yoḥanan’s view (as against the view that it counts as placed). For him blood placed out of its place does not count. First flag: lifeblood remains in the animal; second: the blood was placed out of its place. Where lifeblood remains the priest can collect and place it again, so the offering is not lost; where none remains it is disqualified. -/
namespace Talmud.BloodPlacedOutOfItsPlace
open Catalog

def words : List String := ["רבי", "יוחנן", "אמר", "אידי", "ואידי", "שנתן", "בשתיקה", "ושלא", "במקומו", "לאו", "כמקומו", "דמי", "והא", "דאיכא", "דם", "הנפש", "הא", "דליכא", "דם", "הנפש"]

abbrev countsAsPlaced (inPlace yochananView : Bool) : Bool := inPlace || !yochananView
abbrev stillFit (lifeBloodLeft wrongPlace : Bool) : Bool := !wrongPlace || lifeBloodLeft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["ושלא", "במקומו", "לאו", "כמקומו", "דמי"]) ∧
    (countsAsPlaced false true = false ∧ countsAsPlaced true y = true ∧ countsAsPlaced false false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 7 = ["דאיכא", "דם", "הנפש", "הא", "דליכא", "דם", "הנפש"]) ∧
    (stillFit true true = true ∧ stillFit false true = false ∧ stillFit l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BloodPlacedOutOfItsPlace
