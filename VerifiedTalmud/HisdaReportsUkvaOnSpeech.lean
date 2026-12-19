import VerifiedTalmud.Catalog
/-! 15b:12. Rav Ḥisda reports Mar Ukva’s interpretation. The proof tracks the direction of transmission. The formula gives Mar Ukva as the source of the comparison between the two destruction clauses. It does not assign him the role of reporter. -/
namespace Talmud.HisdaReportsUkvaOnSpeech
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "כל", "המספר", "לשון", "הרע", "ראוי", "לסוקלו", "באבן", "כתיב", "הכא", "אותו", "אצמית", "וכתיב", "התם", "(איכה", "ג,", "נג)", "צמתו", "בבור", "חיי", "וידו", "אבן", "בי"]

def reports (p q : Person) := decide (p = «rav-chisda» ∧ q = «mar-ukva»)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 3).take 3 = ["אמר", "מר", "עוקבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "חסדא", "אמר", "מר", "עוקבא"] ∧
     (words.drop 6).take 4 = ["כל", "המספר", "לשון", "הרע"]) ∧
    (reports «rav-chisda» «mar-ukva» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 15).take 2 = ["אותו", "אצמית"] ∧
     (words.drop 22).take 6 = ["צמתו", "בבור", "חיי", "וידו", "אבן", "בי"]) ∧
    (reports «mar-ukva» «rav-chisda» = false ∧ «rav-chisda» ≠ «mar-ukva») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisdaReportsUkvaOnSpeech
