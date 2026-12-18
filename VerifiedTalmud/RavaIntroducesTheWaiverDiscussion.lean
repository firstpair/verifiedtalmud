import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoMisleadingExamplesOfWaiver
/-! 66b:20. The heading identifies Rava. The opening on 67a:1 places the narrator before Rav Naḥman. Test the reported objection under the continuation’s lack-of-awareness analysis. Read through the answer at 67a:4. An independent benefit prevents the case from isolating waiver even if awareness is granted. -/
namespace Talmud.RavaIntroducesTheWaiverDiscussion
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev isolates1330 := Talmud.TwoMisleadingExamplesOfWaiver.test228

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (Talmud.TwoMisleadingExamplesOfWaiver.paragraph1.take 5 = ["הוה","יתיבנא","קמיה","דרב","נחמן"] ∧ isolates1330 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (aware : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 1 = ["רבא"]) ∧
    (isolates1330 aware true = false ∧ isolates1330 aware false = aware) := by
  refine ⟨by decide, ?_⟩
  cases aware <;> decide

end Talmud.RavaIntroducesTheWaiverDiscussion
