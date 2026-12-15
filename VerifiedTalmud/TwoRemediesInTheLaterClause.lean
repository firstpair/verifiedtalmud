import VerifiedTalmud.Catalog
/-! 111a:9–10. The proposed attribution to Rabbi Neḥemya is under challenge. Document denotes the get and wait denotes deferral of ḥalitza until majority. In the explanation using the Rabbis’ position, isolate the timing requirement. Readiness does not itself perform the release. -/
namespace Talmud.TwoRemediesInTheLaterClause
open Catalog

def paragraph9 : List String := ["אי", "רבי", "נחמיה", "אימא", "סיפא", "מי", "שהיה", "נשוי", "שתי", "יתומות", "קטנה", "וחרשת", "ומת", "בא", "יבם", "על", "הקטנה", "וחזר", "ובא", "על", "החרשת", "או", "שבא", "אחיו", "על", "החרשת", "נאסרו", "שתיהן", "עליו", "כיצד", "תקנתן", "חרשת", "יוצאת", "בגט", "וקטנה", "תמתין", "עד", "שתגדיל", "ותחלוץ"]
def paragraph10 : List String := ["אי", "אמרת", "בשלמא", "חרשת", "קנויה", "ומשויירת", "קטנה", "קנויה", "ואינה", "קנויה", "ורבנן", "היא", "משום", "הכי", "תמתין", "עד", "שתגדיל", "ותחלוץ", "דדלמא", "קדים", "ובעיל", "חרשת", "ברישא", "והויא", "ליה", "ביאה", "דקטנה", "ביאה", "פסולה"]

def words : List String := paragraph9 ++ paragraph10
abbrev remedy (minor : Bool) := if minor then "wait" else "document"
abbrev releaseReady (minor grown : Bool) := !minor || grown

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 1).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 5 = ["אי", "רבי", "נחמיה", "אימא", "סיפא"] ∧
     (words.drop 29).take 10 = ["כיצד", "תקנתן", "חרשת", "יוצאת", "בגט", "וקטנה", "תמתין", "עד", "שתגדיל", "ותחלוץ"]) ∧
    (remedy m = "wait" ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m g : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 49).take 8 = ["ורבנן", "היא", "משום", "הכי", "תמתין", "עד", "שתגדיל", "ותחלוץ"]) ∧
    (releaseReady m g = false ↔ m = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

end Talmud.TwoRemediesInTheLaterClause
