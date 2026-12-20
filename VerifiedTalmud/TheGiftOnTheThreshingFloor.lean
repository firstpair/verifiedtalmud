import VerifiedTalmud.Catalog
/-! 45b:12. Rav Pappa compares coins with produce under Rav Naḥman’s distinction between giving and receiving in exchange. If a cloth can acquire the absent coins, the lack of cash on site alone cannot require this particular workaround. The continuation locates the coins at home. Compare delivery of money with acquisition through a cloth, setting aside land. The discussion later reports Rav Pappa’s retraction. -/
namespace Talmud.TheGiftOnTheThreshingFloor
open Catalog

def words : List String := ["מיתיבי", "היה", "עומד", "בגורן", "ואין", "בידו", "מעות", "אומר", "לחבירו", "הרי", "פירות", "הללו", "נתונים", "לך", "במתנה"]
def context45bp11 : List String := ["אמר", "רב", "פפא", "אפילו", "למ\"ד", "אין", "מטבע", "נעשה", "חליפין", "מיעבד", "הוא", "דלא", "עביד", "חליפין", "אקנויי", "מיקנו", "בחליפין", "מידי", "דהוה", "אפירא", "לרב", "נחמן", "פירא", "לרב", "נחמן", "לאו", "אע\"ג", "דאינהו", "לא", "עבדי", "חליפין", "אקנויי", "מקנו", "בחליפין", "טבעא", "נמי", "לא", "שנא"]
def context46ap1 : List String := ["וחוזר", "ואומר", "הרי", "הן", "מחוללין", "על", "מעות", "שיש", "לי", "בבית", "טעמא", "דאין", "בידו", "מעות", "הא", "אם", "יש", "בידו", "מעות", "ליקני", "להו", "לאידך", "במשיכה", "ופריק", "דהכי", "עדיף", "דהוה", "ליה", "נכרי"]
def context46ap2 : List String := ["ואי", "אמרת", "מטבע", "נקנה", "בחליפין", "ניקנו", "ליה", "מעות", "להיאך", "אגב", "סודר", "ולפרוק", "דלית", "ליה", "סודר", "ונקנינהו", "נהליה", "אגב", "קרקע", "דלית", "ליה", "קרקע"]
def context46ap4 : List String := ["ואף", "רב", "פפא", "הדר", "ביה", "כי", "הא", "דרב", "פפא", "הוו", "ליה", "תריסר", "אלפי", "דינרי", "בי", "חוזאי", "אקנינהו", "לרב", "שמואל", "בר", "אחא", "אגב", "אסיפא", "דביתיה", "כי", "אתא", "נפק", "לאפיה", "עד", "תווך"]


def canTransfer (cashHere exchange cloth : Bool) := cashHere || (exchange && cloth)
def giftNeeded (cashHere exchange cloth : Bool) := !(canTransfer cashHere exchange cloth)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context45bp11.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context45bp11.drop 20).take 2 = ["לרב", "נחמן"]) else
  false

theorem proposal (exchange cloth : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 6 = ["היה", "עומד", "בגורן", "ואין", "בידו", "מעות"] ∧
     (words.drop 9).take 6 = ["הרי", "פירות", "הללו", "נתונים", "לך", "במתנה"]) ∧
    ((giftNeeded false exchange cloth = false ↔ exchange = true ∧ cloth = true) ∧ giftNeeded true exchange cloth = false) := by
  refine ⟨by decide, ?_⟩
  cases exchange <;> cases cloth <;> decide

theorem challenge (cloth : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context46ap1.drop 2).take 8 = ["הרי", "הן", "מחוללין", "על", "מעות", "שיש", "לי", "בבית"] ∧
     (context46ap2.drop 5).take 6 = ["ניקנו", "ליה", "מעות", "להיאך", "אגב", "סודר"] ∧
     (context46ap4.drop 0).take 5 = ["ואף", "רב", "פפא", "הדר", "ביה"] ∧
     (words.drop 0).take 7 = ["מיתיבי", "היה", "עומד", "בגורן", "ואין", "בידו", "מעות"]) ∧
    (canTransfer false true cloth ≠ canTransfer false false cloth ↔ cloth = true) := by
  refine ⟨by decide, ?_⟩
  cases cloth <;> decide

end Talmud.TheGiftOnTheThreshingFloor
