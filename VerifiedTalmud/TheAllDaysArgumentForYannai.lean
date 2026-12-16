import VerifiedTalmud.Catalog
/-! 93a:9. Rabbi Ḥiyya approves Rabbi Yannai’s action described above. The exposition adds Shabbat and Festivals to ordinary days. Overlap of the two does not leave any day uncovered. The objection assumes that a merely rabbinic restriction cannot by itself require biblical permission. A separate issue remains possible, as the next page illustrates with advance tithing. -/
namespace Talmud.TheAllDaysArgumentForYannai
open Catalog

def words : List String := ["א\"ל", "שפיר", "עבדת", "דתניא", "(דברים", "יד,", "כג)", "למען", "תלמד", "ליראה", "את", "ה'", "אלהיך", "כל", "הימים", "אלו", "שבתות", "ויו\"ט", "למאי", "הלכתא", "אילימא", "לעשורי", "ומיכל", "איצטריך", "קרא", "למישרי", "טלטול", "דרבנן"]

abbrev ordinary950 (sabbath festival : Bool) := !sabbath && !festival
abbrev included950 (sabbath festival : Bool) := ordinary950 sabbath festival || sabbath || festival
abbrev needs950 (rabbinicOnly independentIssue : Bool) := !rabbinicOnly || independentIssue

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 1 = ["א\"ל"]) else
  if p = «rabbi-yannai» then decide ((words.drop 1).take 2 = ["שפיר", "עבדת"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 3 = ["א\"ל", "שפיר", "עבדת"] ∧
     (words.drop 13).take 5 = ["כל", "הימים", "אלו", "שבתות", "ויו\"ט"]) ∧
    (included950 s f = true ∧ (ordinary950 s f = false ↔ s = true ∨ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (extra : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 23).take 5 = ["איצטריך", "קרא", "למישרי", "טלטול", "דרבנן"]) ∧
    (needs950 true extra = true ↔ extra = true) := by
  refine ⟨by decide, ?_⟩
  cases extra <;> decide

end Talmud.TheAllDaysArgumentForYannai
