import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 72b:18–20. The flag records the assessment that he died of the first illness. The second flag marks passing directly into another illness, as Mar son of Rav Yosef explains in Rava’s name. -/
namespace Talmud.IllnessToIllness
open Catalog

def paragraph18 : List String := ["תנן", "זה", "גיטך", "מהיום", "אם", "מתי", "מחולי", "זה", "ועמד", "והלך", "בשוק", "וחלה", "ומת", "אומדים", "אותו", "אם", "מחמת", "חולי", "הראשון", "מת", "ה\"ז", "גט", "אם", "לאו", "אינו", "גט", "וא\"א", "אם", "עמד", "חוזר", "למה", "לי", "אומדנא", "הרי", "עמד"]
def paragraph19 : List String := ["אמר", "מר", "בריה", "דרב", "יוסף", "משמיה", "דרבא", "שניתק", "מחולי", "לחולי"]
def paragraph20 : List String := ["והא", "עמד", "קתני", "עמד", "מחולי", "זה", "ונפל", "לחולי", "אחר", "והא", "הלך", "בשוק", "קתני", "הלך", "על", "משענתו"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev valid (firstIllness : Bool) := firstIllness
abbrev recovered (stood otherIllness : Bool) := stood && !otherIllness

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-yosef» then decide ((words.drop 36).take 4 = ["מר", "בריה", "דרב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 40).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «mar-b-rav-yosef» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 5 = ["אם", "מחמת", "חולי", "הראשון", "מת"]) ∧
    (valid f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s o : Bool) :
    (inPassage «mar-b-rav-yosef» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 3 = ["שניתק", "מחולי", "לחולי"] ∧
     (words.drop 58).take 3 = ["הלך", "על", "משענתו"]) ∧
    (recovered s o = false ↔ s = false ∨ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.IllnessToIllness
