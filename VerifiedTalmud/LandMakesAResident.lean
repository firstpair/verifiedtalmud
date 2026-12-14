import VerifiedTalmud.Catalog
/-! 11a:5–6. The third flag marks the stricter report of Rabban Shimon ben Gamliel’s view. Land fit for a dwelling; the Gemara concludes that two tanna’im report his view differently. -/
namespace Talmud.LandMakesAResident
open Catalog

def paragraph5 : List String := ["ואם", "קנה", "בה", "בית", "דירה", "הרי", "הוא", "כאנשי", "העיר:", "מתניתין", "דלא", "כרשב\"ג", "דתניא", "רבן", "שמעון", "ב\"ג", "אומר", "אם", "קנה", "בה", "קרקע", "כל", "שהוא", "הרי", "הוא", "כאנשי", "העיר"]
def paragraph6 : List String := ["והא", "תניא", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אם", "קנה", "שם", "קרקע", "הראויה", "לבית", "דירה", "הרי", "הוא", "כאנשי", "העיר", "תרי", "תנאי", "ואליבא", "דרבן", "שמעון", "בן", "גמליאל:"]

def words : List String := paragraph5 ++ paragraph6
abbrev resident (boughtLand fitForDwelling stricterVersion : Bool) := boughtLand && (fitForDwelling || !stricterVersion)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 30).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 17).take 10 = ["אם", "קנה", "בה", "קרקע", "כל", "שהוא", "הרי", "הוא", "כאנשי", "העיר"]) ∧
    (resident true f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 34).take 11 = ["אם", "קנה", "שם", "קרקע", "הראויה", "לבית", "דירה", "הרי", "הוא", "כאנשי", "העיר"]) ∧
    (resident true f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LandMakesAResident
