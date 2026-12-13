import VerifiedTalmud.Catalog
/-! 113a:8–10. Rava’s comparison with removing vegetables challenges the mere formation of hollows. The reply distinguishes an indoor risk of deliberately leveling them. In that explanation the difference between settings matters just when this risk is admitted. Holding incidental formation fixed, two cases both meet the indoor leveling rationale only when both are indoors and both carry the added risk. This tests the response to Rava independently of the subsequent report about the loom beams. -/
namespace Talmud.RavaOnThePostsAndTheRadishes
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כלי", "קיואי", "מותר", "לטלטלן", "בשבת", "בעו", "מיניה", "מרב", "יהודה", "כובד", "העליון", "וכובד", "התחתון", "מהו", "אין", "ולאו", "ורפיא", "בידיה", "איתמר", "אמר", "רב", "נחמן", "אמר", "שמואל", "כלי", "קיואי", "מותר", "לטלטלן", "בשבת", "אפילו", "כובד", "העליון", "וכובד", "התחתון", "אבל", "לא", "את", "העמודים"]
def paragraph9 : List String := ["א\"ל", "רבא", "לרב", "נחמן", "מאי", "שנא", "עמודים", "דלא", "אילימא", "דקעביד", "גומות", "גומות", "ממילא", "קא", "הויין", "דתנן", "הטומן", "לפת", "וצנונות", "תחת", "הגפן", "אם", "מקצת", "עליו", "מגולין", "אינו", "חושש", "לא", "משום", "כלאים", "ולא", "משום", "שביעית", "ולא", "משום", "מעשר", "וניטלין", "בשבת"]
def paragraph10 : List String := ["בשדה", "לא", "אתי", "לאשוויי", "גומות", "הכא", "בבית", "אתי", "לאשוויי", "גומות", "בעא", "מיניה", "ר'", "יוחנן", "מרבי", "יהודה", "בר", "ליואי", "כלי", "קיואי", "כגון", "כובד", "העליון", "וכובד", "התחתון", "מהו", "לטלטלן", "בשבת", "אמר", "ליה", "אין", "מטלטלין", "מה", "טעם", "לפי", "שאין", "ניטלין:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def reason (inside risk : Bool) := inside && risk

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 44).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 45).take 2 = ["לרב", "נחמן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 94).take 1 = ["יוחנן"]) else
  false

theorem textualCase (risk : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 4 = ["אבל", "לא", "את", "העמודים"] ∧
     (words.drop 54).take 4 = ["גומות", "ממילא", "קא", "הויין"] ∧
     (words.drop 81).take 10 = ["בשדה", "לא", "אתי", "לאשוויי", "גומות", "הכא", "בבית", "אתי", "לאשוויי", "גומות"]) ∧
    (reason true risk ≠ reason false risk ↔ risk = true) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> decide

theorem consequence (a b r s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 59).take 5 = ["הטומן", "לפת", "וצנונות", "תחת", "הגפן"] ∧
     (words.drop 79).take 2 = ["וניטלין", "בשבת"] ∧
     (words.drop 86).take 5 = ["הכא", "בבית", "אתי", "לאשוויי", "גומות"]) ∧
    ((reason a r && reason b s) = true ↔ (a && b) = true ∧ (r && s) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases r <;> cases s <;> decide

end Talmud.RavaOnThePostsAndTheRadishes
