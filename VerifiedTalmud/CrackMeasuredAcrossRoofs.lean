import VerifiedTalmud.Catalog
/-! 157b:1. In Rav Yehuda’s account in Rav’s name take one handbreadth as a positive number of fine units. The test includes exact equality and excludes a gap one unit narrower. Distinguish sealing the window from using the tied vessel as a gauge. The account supplies a precedent for this purposeful measurement, with no general claim for unrelated measuring on Shabbat. -/
namespace Talmud.CrackMeasuredAcrossRoofs
open Catalog

def words : List String := ["וגיגית", "סדוקה", "מונחת", "על", "גבן", "ופקקו", "את", "המאור", "בטפיח", "וקשרו", "את", "המקידה", "בגמי", "לידע", "אם", "יש", "שם", "בגיגית", "פותח", "טפח", "אם", "לאו:"]

def context157ap13 : List String := ["שפקקו", "את", "המאור", "בטפיח", "וקשרו", "את", "המקידה", "בגמי:", "אמר", "רב", "יהודה", "אמר", "רב", "הילקטי", "קטנה", "היתה", "בין", "שני", "בתים", "[וטומאה", "היתה", "שם]"]
def context157bp2 : List String := ["ומדבריהם", "למדנו", "שפוקקין", "ומודדין", "וקושרין", "בשבת:", "עולא", "איקלע", "לבי", "ריש", "גלותא", "חזייה", "לרבה", "בר", "רב", "הונא", "דיתיב", "באוונא", "דמיא", "וקא", "משח", "ליה", "אמר", "ליה", "אימר", "דאמרי", "רבנן", "מדידה", "דמצוה", "דלאו", "מצוה", "מי", "אמור", "אמר", "ליה", "מתעסק", "בעלמא", "אנא:"]
def opening (unit width : Nat) := decide (unit ≤ width)
def measured (vessel tied : Bool) := vessel && tied
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context157ap13.drop 8).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context157ap13.drop 11).take 3 = ["אמר", "רב", "הילקטי"]) else
  false

theorem textualCase (u : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 9 = ["לידע", "אם", "יש", "שם", "בגיגית", "פותח", "טפח", "אם", "לאו:"]) ∧
    (0 < u → opening u u = true ∧ opening u (u-1) = false) := by
  refine ⟨by decide, ?_⟩
  simp [opening]
  omega

theorem consequence (tied : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 8 = ["ופקקו", "את", "המאור", "בטפיח", "וקשרו", "את", "המקידה", "בגמי"]) ∧
    (((context157bp2.drop 2).take 4 = ["שפוקקין", "ומודדין", "וקושרין", "בשבת:"]) ∧ (measured true tied = tied ∧ measured false tied = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases tied <;> decide

end Talmud.CrackMeasuredAcrossRoofs
