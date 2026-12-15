import VerifiedTalmud.Catalog
/-! 73a:6. The verse describes no rescuer. The model asks whether someone is present who can provide effective help. Where someone is present the teaching calls for effective rescue. The model tracks capacity to help without choosing a particular intervention. -/
namespace Talmud.YishmaelsSchoolOnAnAvailableRescuer
open Catalog

def words : List String := ["ונערה", "מאורסה", "גופה", "מנלן", "כדתנא", "דבי", "ר'", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "(דברים", "כב,", "כז)", "ואין", "מושיע", "לה", "הא", "יש", "מושיע", "לה", "בכל", "דבר", "שיכול", "להושיע"]

abbrev dutyPossible (present canHelp : Bool) := present && canHelp

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 10).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 3 = ["ואין", "מושיע", "לה"]) ∧
    (dutyPossible false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 8 = ["הא", "יש", "מושיע", "לה", "בכל", "דבר", "שיכול", "להושיע"]) ∧
    (dutyPossible true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.YishmaelsSchoolOnAnAvailableRescuer
