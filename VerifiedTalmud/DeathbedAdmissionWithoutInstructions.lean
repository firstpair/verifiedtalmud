import VerifiedTalmud.Catalog
/-! 175a:8–9. Pair designation of witnesses with seriousness and instructions to write with constructive documentation. Limit the test to the two doubts. Assume seriousness at death and treat the words as written and delivered. -/
namespace Talmud.DeathbedAdmissionWithoutInstructions
open Catalog

def paragraph8 : List String := ["בעי", "רבא", "שכיב", "מרע", "שהודה", "מהו", "צריך", "לומר", "אתם", "עדי", "או", "אין", "צריך", "לומר", "אתם", "עדי", "צריך", "שיאמר", "כתובו", "או", "אין", "צריך", "לומר", "כתובו", "אדם", "משטה", "בשעת", "מיתה", "או", "אין", "אדם", "משטה", "בשעת", "מיתה"]
def paragraph9 : List String := ["בתר", "דבעיא", "הדר", "פשטה", "אין", "אדם", "משטה", "בשעת", "מיתה", "ודברי", "שכ\"מ", "ככתובין", "וכמסורין", "דמו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev effective (serious constructive witnesses write : Bool) := (serious || witnesses) && (constructive || write)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["בעי", "רבא", "שכיב", "מרע", "שהודה", "מהו"] ∧
     (words.drop 6).take 4 = ["צריך", "לומר", "אתם", "עדי"] ∧
     (words.drop 16).take 3 = ["צריך", "שיאמר", "כתובו"]) ∧
    (effective s c false false = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (w d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 38).take 10 = ["אין", "אדם", "משטה", "בשעת", "מיתה", "ודברי", "שכ\"מ", "ככתובין", "וכמסורין", "דמו:"]) ∧
    (effective true true w d = effective true true false false ∧ effective true true w d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.DeathbedAdmissionWithoutInstructions
