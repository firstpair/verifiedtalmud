import VerifiedTalmud.Catalog
/-! 23b:14–15. Use a possible explanation requiring financial exposure in the speaker’s admission. The field owner has it and the witnesses do not. Use testimony concerning others as a hypothetical requirement. This illustrates the unfinished converse argument. -/
namespace Talmud.WhyTheFieldAndWitnessCasesAreNeeded
open Catalog

def paragraph14 : List String := ["גמ׳", "כל", "הני", "למה", "לי", "צריכי", "דאי", "תנא", "מודה", "רבי", "יהושע", "משום", "דאיכא", "דררא", "דממונא", "אבל", "עדים", "דליכא", "דררא", "דממונא", "אימא", "לא"]
def paragraph15 : List String := ["ואי", "תנא", "עדים", "משום", "דלעלמא", "אבל", "איהו", "דלנפשיה"]

def words : List String := paragraph14 ++ paragraph15
abbrev accepts (financial forOthers requireStake : Bool) := if requireStake then financial else forOthers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 9).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 7 = ["מודה", "רבי", "יהושע", "משום", "דאיכא", "דררא", "דממונא"] ∧
     (words.drop 15).take 7 = ["אבל", "עדים", "דליכא", "דררא", "דממונא", "אימא", "לא"]) ∧
    (accepts true false true = true ∧ accepts false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 22).take 8 = ["ואי", "תנא", "עדים", "משום", "דלעלמא", "אבל", "איהו", "דלנפשיה"]) ∧
    (accepts false true false = true ∧ accepts true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyTheFieldAndWitnessCasesAreNeeded
