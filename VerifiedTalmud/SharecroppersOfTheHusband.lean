import VerifiedTalmud.Catalog
/-! 80a:11–12. The flags mark that no one else would have worked the field and that he entered it. There no one else would work; here the husband would, so the comparison fails. Rava bar Rav Ḥanan, who raised it, has no catalog entry and is not linked. The flags mark the husband leaving and the husband being a sharecropper himself. Only if he could work the land himself do they leave with him. -/
namespace Talmud.SharecroppersOfTheHusband
open Catalog

def paragraph11 : List String := ["התם", "ליכא", "איניש", "דטרח", "הכא", "איכא", "בעל", "דטרח"]
def paragraph12 : List String := ["מאי", "הוי", "עלה", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "חזינן", "אי", "בעל", "אריס", "הוא", "איסתלק", "ליה", "בעל", "אסתלקו", "להו", "אי", "בעל", "לאו", "אריס", "הוא", "ארעא", "לאריסי", "קיימא"]

def words : List String := paragraph11 ++ paragraph12
abbrev likePlanter (noOtherWorker entered : Bool) : Bool := noOtherWorker && entered
abbrev croppersLeave (husbandLeaves husbandIsSharecropper : Bool) : Bool := husbandLeaves && husbandIsSharecropper

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 11).take 6 = ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 8 = ["התם", "ליכא", "איניש", "דטרח", "הכא", "איכא", "בעל", "דטרח"]) ∧
    (likePlanter false e = false ∧ likePlanter true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l s : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 18).take 9 = ["אי", "בעל", "אריס", "הוא", "איסתלק", "ליה", "בעל", "אסתלקו", "להו"]) ∧
    (croppersLeave l s = true ↔ l = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.SharecroppersOfTheHusband
