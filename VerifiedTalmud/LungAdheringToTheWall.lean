import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48a:3–4. The second flag is whether a flaw is found in the wall. The first flag selects Rava’s rule, which admits no test; otherwise the result of the test decides. -/
namespace Talmud.LungAdheringToTheWall
open Catalog

def paragraph3 : List String := ["היכי", "עבדינן", "אמר", "רבא", "רבין", "בר", "שבא", "אסברה", "לי", "מייתינן", "סכינא", "דחליש", "פומיה", "ומפרקינן", "לה", "אי", "איכא", "ריעותא", "בדופן", "תלינן", "בתר", "דופן", "ואי", "לא", "מחמת", "ריאה", "הוא", "וטרפה", "ואע\"ג", "דלא", "קא", "מפקא", "זיקא"]
def paragraph4 : List String := ["רב", "נחמיה", "בריה", "דרב", "יוסף", "בדיק", "לה", "בפשורי", "אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "הונא", "בריה", "דרב", "פפי", "לרבינא", "הא", "דרב", "נחמיה", "בריה", "דרב", "יוסף", "אתון", "אהא", "מתניתו", "לה", "אנן", "אדרבא", "מתנינן", "לה", "דאמר", "רבא", "הני", "תרתי", "אוני", "דריאה", "דסריכן", "להדדי", "לית", "להו", "בדיקותא", "לאכשורי", "רב", "נחמיה", "בריה", "דרב", "יוסף", "בדיק", "לה", "בפשורי"]

def words : List String := paragraph3 ++ paragraph4
abbrev tereifa (adhesion wallFlawed : Bool) := adhesion && !wallFlawed
abbrev permittedAfterTest (ravaRule passes : Bool) := !ravaRule && passes

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 3 = ["אמר", "רבא", "רבין"]) else
  if p = «rav-nehemyah-b-rav-yosef» then decide ((words.drop 34).take 4 = ["נחמיה", "בריה", "דרב", "יוסף"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nehemyah-b-rav-yosef» = true ∧
     (words.drop 15).take 7 = ["אי", "איכא", "ריעותא", "בדופן", "תלינן", "בתר", "דופן"]) ∧
    (tereifa true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nehemyah-b-rav-yosef» = true ∧
     (words.drop 74).take 4 = ["לית", "להו", "בדיקותא", "לאכשורי"]) ∧
    (permittedAfterTest true p = false ∧ (permittedAfterTest false p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LungAdheringToTheWall
