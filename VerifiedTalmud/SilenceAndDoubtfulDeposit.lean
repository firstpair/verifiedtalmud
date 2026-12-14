import VerifiedTalmud.Catalog
/-! 37b:1–2. The second flag selects the view that treats silence as admission in general. The passage explains why silence toward each claimant here need not be one. The flag records that he already took the object. He should not take it, yet once taken he does not return it. -/
namespace Talmud.SilenceAndDoubtfulDeposit
open Catalog

def paragraph1 : List String := ["צווח", "מ\"ד", "הלה", "צווח", "אבל", "שתיקה", "כהודאה", "ומ\"ד", "הלה", "שותק", "שתיקה", "דהכא", "לאו", "כהודאה", "הוא", "מצי", "אמר", "ליה", "האי", "דשתיקי", "לכל", "חד", "וחד", "דאמינא", "דלמא", "האי", "הוא"]
def paragraph2 : List String := ["אמר", "מר", "מניח", "גזילה", "ביניהם", "ומסתלק", "ושקלי", "לה", "כולהו", "ואזלי", "והאמר", "רבי", "אבא", "בר", "זבדא", "אמר", "רב", "כל", "ספק", "הינוח", "לכתחלה", "לא", "יטול", "ואם", "נטל", "לא", "יחזיר", "אמר", "רב", "ספרא", "ויניח"]

def words : List String := paragraph1 ++ paragraph2
abbrev admits (silent view : Bool) := silent && view
abbrev keeps (took : Bool) := took

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 39).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «rav» then decide ((words.drop 42).take 3 = ["אמר", "רב", "כל"]) else
  if p = «rav-safra» then decide ((words.drop 56).take 1 = ["ספרא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 5).take 2 = ["שתיקה", "כהודאה"]) ∧
    (admits true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (t : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 47).take 7 = ["לכתחלה", "לא", "יטול", "ואם", "נטל", "לא", "יחזיר"]) ∧
    (keeps t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SilenceAndDoubtfulDeposit
