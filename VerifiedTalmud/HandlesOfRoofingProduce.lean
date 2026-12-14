import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:10–11. The flags mark waste exceeding the food, waste exceeding the handles, and handles counting with the food. Aḥerim count the handles; the first tanna does not. The flags mark produce cut for food and the intent to roof with it. Produce cut for roofing has no handles; the baraita speaks of produce cut for food and then assigned to roofing. The plain Rav Menashya of this paragraph is Rav Menashya bar Gadda, named just before. -/
namespace Talmud.HandlesOfRoofingProduce
open Catalog

def paragraph10 : List String := ["מאי", "לאו", "בהא", "קא", "מיפלגי", "דמר", "סבר", "יש", "להן", "ידות", "ומר", "סבר", "אין", "להן", "ידות"]
def paragraph11 : List String := ["לרבי", "אבא", "ודאי", "תנאי", "היא", "לרב", "מנשיא", "בר", "גדא", "מי", "לימא", "תנאי", "היא", "אמר", "לך", "רב", "מנשיא", "דכולי", "עלמא", "סברי", "הקוצר", "לסכך", "אין", "לו", "ידות", "והכא", "במאי", "עסקינן", "כגון", "שקוצצן", "לאכילה", "ונמלך", "עליהן", "לסיכוך"]

def words : List String := paragraph10 ++ paragraph11
abbrev fit (wasteOverFood wasteOverHandles handlesCount : Bool) := wasteOverFood && (!handlesCount || wasteOverHandles)
abbrev hasHandles (cutForFood roofingIntent : Bool) := cutForFood || !roofingIntent

def inPassage (p : Person) : Bool :=
  if p = «rav-menashya-b-gada» then decide ((words.drop 20).take 4 = ["לרב", "מנשיא", "בר", "גדא"]) else
  if p = «rabbi-abba» then decide ((words.drop 15).take 2 = ["לרבי", "אבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-menashya-b-gada» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 5).take 10 = ["דמר", "סבר", "יש", "להן", "ידות", "ומר", "סבר", "אין", "להן", "ידות"]) ∧
    (fit true false true = false ∧ fit true w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-menashya-b-gada» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 35).take 5 = ["הקוצר", "לסכך", "אין", "לו", "ידות"]) ∧
    (hasHandles false true = false ∧ hasHandles true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HandlesOfRoofingProduce
