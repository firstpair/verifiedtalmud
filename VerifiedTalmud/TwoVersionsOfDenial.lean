import VerifiedTalmud.Catalog
/-! 17b:10. Separate two report variants by the clause expressly disclaimed in each. Silence in a version does not establish assent. -/
namespace Talmud.TwoVersionsOfDenial
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "אמר", "לן", "רב", "סמא", "בריה", "דרב", "משרשיא", "משמך", "דאמרת", "ליה", "משמיה", "דרבא", "צריכא", "בדיקה", "אבישרא", "ואטופרא", "ואתלתא", "רוחתא", "אמר", "ליה", "אבישרא", "ואטופרא", "אמרי", "ואתלתא", "רוחתא", "לא", "אמרי", "איכא", "דאמרי", "אבישרא", "ואטופרא", "ואתלתא", "רוחתא", "אמרי", "משמיה", "דרבא", "לא", "אמרי"]

inductive Clause where | detail | attribution deriving DecidableEq
def disclaims (second : Bool) := if second then Clause.attribution else Clause.detail

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rava» then decide ((words.drop 15).take 2 = ["משמיה", "דרבא"]) else
  false

theorem variants  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 4 = ["ואתלתא", "רוחתא", "לא", "אמרי"] ∧
     (words.drop 32).take 2 = ["איכא", "דאמרי"] ∧
     (words.drop 39).take 4 = ["משמיה", "דרבא", "לא", "אמרי"]) ∧
    (disclaims false = .detail ∧ disclaims true = .attribution) := by
  refine ⟨by decide, ?_⟩
  decide

theorem identify (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 2 = ["לא", "אמרי"] ∧
     (words.drop 39).take 4 = ["משמיה", "דרבא", "לא", "אמרי"]) ∧
    (disclaims a = disclaims b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoVersionsOfDenial
