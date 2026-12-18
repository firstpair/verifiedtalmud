import VerifiedTalmud.Catalog
/-! 19a:1–2. The flags say whether both come from one house and whether Torah law alone is considered. One is taken and the other exempt; the rabbis decreed otherwise. -/
namespace Talmud.TwoYevamotFromTwoHouses
open Catalog

def paragraph1 : List String := ["מבית", "אחד", "יבומי", "חדא", "ואיפטור", "אידך", "לא", "דדלמא", "אין", "זיקה", "ככנוסה", "והוו", "להו", "שתי", "יבמות", "הבאות", "משני", "בתים", "אלמא", "מספקא", "ליה"]
def paragraph2 : List String := ["וכי", "תימא", "מדאורייתא", "ה\"נ", "דמייבמא", "חדא", "ומפטרא", "חדא", "ומדרבנן", "הוא", "דאסור", "גזירה", "משום", "שמא", "יאמרו", "ב'", "יבמות", "הבאות", "משני", "בתים", "חדא", "מייבמא", "ואידך", "מיפטרא", "בולא", "כלום"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempts2338 (oneHouse torahLaw : Bool) := oneHouse || torahLaw

theorem textualCase  :
    ((words.drop 2).take 5 = ["יבומי", "חדא", "ואיפטור", "אידך", "לא"]) ∧
    (exempts2338 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["ה\"נ", "דמייבמא", "חדא", "ומפטרא", "חדא"]) ∧
    (exempts2338 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoYevamotFromTwoHouses
