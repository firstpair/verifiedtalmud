import VerifiedTalmud.Catalog
/-! 4b:5–6. The first flag marks a bill brought between regions overseas, the second that witnesses are available to ratify it. On Rava’s view everyone agrees the declaration exists because witnesses are not available. The inference that within one overseas region no declaration is needed fits Rava’s reason and is difficult for Rabba’s. -/
namespace Talmud.RavaAndRabbaOnTheOverseasDeclaration
open Catalog

def paragraph5 : List String := ["ורבא", "מתרץ", "לטעמיה", "דכולי", "עלמא", "לפי", "שאין", "עדים", "מצויין", "לקיימו", "ורבנן", "בתראי", "לפרושי", "טעמיה", "דתנא", "קמא", "הוא", "דאתו"]
def paragraph6 : List String := ["תנן", "המביא", "גט", "ממדינה", "למדינה", "במדינת", "הים", "צריך", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "הא", "באותה", "מדינה", "במדינת", "הים", "לא", "צריך", "לרבא", "ניחא", "לרבה", "קשיא"]

def words : List String := paragraph5 ++ paragraph6
abbrev mustDeclare (betweenRegionsOverseas witnessesAvailable : Bool) : Bool := betweenRegionsOverseas && !witnessesAvailable
abbrev fitsMishna (p : Person) : Bool := decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ורבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 40).take 1 = ["לרבה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 3 = ["ורבא", "מתרץ", "לטעמיה"]) ∧
    (mustDeclare true false = true ∧ mustDeclare o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 38).take 4 = ["לרבא", "ניחא", "לרבה", "קשיא"]) ∧
    (fitsMishna «rava» = true ∧ fitsMishna «rabbah-b-nachmani» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAndRabbaOnTheOverseasDeclaration
