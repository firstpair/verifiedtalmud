import VerifiedTalmud.Catalog
/-! 27a:3–4. The first flag says the consecrated animal is blemished, the second that it is consecrated for the altar. For a blemished altar offering the term can mean redemption. The first flag says his hand is on the consecrated animal, the second that it is blemished. With his hand on the consecrated animal it becomes non-sacred; on the non-sacred one, that becomes consecrated. -/
namespace Talmud.InPlaceOfAsDesacralizationOrSubstitution
open Catalog

def paragraph3 : List String := ["אמר", "רבא", "אפילו", "בקדשי", "מזבח", "משכחת", "לה", "לישנא", "דאחולי", "הוא", "כגון", "שהיה", "הקדש", "בעל", "מום"]
def paragraph4 : List String := ["א\"ר", "אשי", "אפילו", "בבעל", "מום", "נמי", "משכחת", "לה", "לישנא", "דאחולי", "ומשכחת", "לישנא", "דאתפוסי", "ידו", "אקודש", "חול", "הוי", "ידו", "אחול", "קודש", "הוה"]

def words : List String := paragraph3 ++ paragraph4
abbrev desacralizes (blemished altarOffering : Bool) := blemished || !altarOffering
abbrev meansDesacralize (handOnSacred blemished : Bool) := blemished && handOnSacred

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "אפילו", "בקדשי"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 3 = ["אשי", "אפילו", "בבעל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["כגון", "שהיה", "הקדש", "בעל", "מום"]) ∧
    (desacralizes b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 28).take 8 = ["ידו", "אקודש", "חול", "הוי", "ידו", "אחול", "קודש", "הוה"]) ∧
    (meansDesacralize h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.InPlaceOfAsDesacralizationOrSubstitution
