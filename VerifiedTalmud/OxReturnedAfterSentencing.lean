import VerifiedTalmud.Catalog
/-! 98b:6–7. The first flag marks that the ox was already sentenced, the second Rabbi Ya’akov’s view. Before sentencing, the return is valid on every view. After sentencing, the Rabbis hold the return invalid, while Rabbi Ya’akov holds it valid. Rav Ḥisda attributes the mishna to Rabbi Ya’akov. The tanna Rabbi Ya’akov is assumed to be Rabbi Ya’akov ben Korshai. -/
namespace Talmud.OxReturnedAfterSentencing
open Catalog

def paragraph6 : List String := ["חמץ", "ועבר", "עליו", "הפסח", "אומר", "לו", "הרי", "שלך", "לפניך:", "מאן", "תנא", "אומרין", "באיסורי", "הנאה", "הרי", "שלך", "לפניך", "אמר", "רב", "חסדא", "ר'", "יעקב", "היא", "דתניא", "שור", "שהמית", "עד", "שלא", "נגמר", "דינו", "מכרו", "מכור", "הקדישו", "מוקדש", "שחטו", "בשרו", "מותר", "החזירו", "שומר", "לבעליו", "מוחזר"]
def paragraph7 : List String := ["משנגמר", "דינו", "מכרו", "אינו", "מכור", "הקדישו", "אינו", "מוקדש", "שחטו", "בשרו", "אסור", "החזירו", "שומר", "לבעליו", "אינו", "מוחזר", "רבי", "יעקב", "אומר", "אף", "משנגמר", "דינו", "החזירו", "שומר", "לבעליו", "מוחזר"]

def words : List String := paragraph6 ++ paragraph7
abbrev returnValid (sentenced yaakov : Bool) : Bool := !sentenced || yaakov

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 17).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 57).take 3 = ["רבי", "יעקב", "אומר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 37).take 4 = ["החזירו", "שומר", "לבעליו", "מוחזר"]) ∧
    (returnValid false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 57).take 6 = ["רבי", "יעקב", "אומר", "אף", "משנגמר", "דינו"]) ∧
    (returnValid true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.OxReturnedAfterSentencing
