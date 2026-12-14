import VerifiedTalmud.Catalog
/-! 33b:12–13. The flags mark an animal and the thief slaughtering and selling it, which makes the fine fourfold or fivefold. One might think the owner would not cede so large a payment to the bailee, so the mishna must say it. The flags mark a thing already in existence, a thing likely to come, such as dates of a palm, and Rabbi Meir’s view. Even Rabbi Meir lets one transfer only what is likely to come; the double payment is neither, so it cannot be transferred. -/
namespace Talmud.DoublePaymentNotYetInTheWorld
open Catalog

def paragraph12 : List String := ["ואי", "תנא", "כלים", "הוה", "אמינא", "כלים", "הוא", "דקמקני", "ליה", "כפילא", "משום", "דלא", "נפיש", "כפלייהו", "אבל", "בהמה", "דכי", "טבח", "ומכר", "משלם", "תשלומי", "ד'", "וה'", "אימא", "לא", "מקני", "ליה", "כפילא", "צריכא"]
def paragraph13 : List String := ["מתקיף", "לה", "רמי", "בר", "חמא", "והא", "אין", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם", "ואפילו", "לר\"מ", "דאמר", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם", "ה\"מ", "כגון", "פירות", "דקל", "דעבידי", "דאתו"]

def words : List String := paragraph12 ++ paragraph13
abbrev mightTransfer (animal slaughteredAndSold : Bool) := !(animal && slaughteredAndSold)
abbrev canTransfer (born likelyToCome meirView : Bool) := born || (meirView && likelyToCome)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 31).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 14).take 5 = ["אבל", "בהמה", "דכי", "טבח", "ומכר"]) ∧
    (mightTransfer true true = false ∧ mightTransfer false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l m : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 34).take 8 = ["והא", "אין", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]) ∧
    (canTransfer false false m = false ∧ canTransfer false true true = true ∧ canTransfer true l m = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

end Talmud.DoublePaymentNotYetInTheWorld
