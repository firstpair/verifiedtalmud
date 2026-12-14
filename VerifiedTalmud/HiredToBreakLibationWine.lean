import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 63b:12–13. Count Rav Naḥman, Ulla, Avimi bar Pappi and Rabbi Ḥiyya bar Ami as one each. A true flag marks that concern. -/
namespace Talmud.HiredToBreakLibationWine
open Catalog

def paragraph12 : List String := ["יתיב", "רב", "נחמן", "ועולא", "ואבימי", "בר", "פפי", "ויתיב", "רבי", "חייא", "בר", "אמי", "גבייהו", "ויתבי", "וקא", "מיבעיא", "להו", "שכרו", "לשבור", "ביין", "נסך", "מהו", "מי", "אמרינן", "כיון", "דרוצה", "בקיומו", "אסור", "או", "דלמא", "כל", "למעוטי", "תיפלה", "שפיר", "דמי"]
def paragraph13 : List String := ["אר\"נ", "ישבור", "ותבא", "עליו", "ברכה", "לימא", "מסייע", "ליה", "אין", "עודרין", "עם", "העובד", "כוכבים", "בכלאים"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayBreak (_wantsItKeptMeanwhile : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-ami» then decide ((words.drop 9).take 3 = ["חייא", "בר", "אמי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["יתיב", "רב", "נחמן"]) else
  if p = «ulla» then decide ((words.drop 3).take 1 = ["ועולא"]) else
  if p = «abime-b-pappai» then decide ((words.drop 4).take 3 = ["ואבימי", "בר", "פפי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     inPassage «abime-b-pappai» = true ∧
     (words.drop 17).take 5 = ["שכרו", "לשבור", "ביין", "נסך", "מהו"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w : Bool) :
    (inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     inPassage «abime-b-pappai» = true ∧
     (words.drop 36).take 4 = ["ישבור", "ותבא", "עליו", "ברכה"]) ∧
    (mayBreak w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HiredToBreakLibationWine
