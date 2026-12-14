import VerifiedTalmud.Catalog
/-! 81a:10–11. Rav Dimi son of Rav Huna of Dimhorya proposes a second animal with eighty loaves, enough for two thanks offerings of forty loaves each. He has no catalog entry and is not linked. The flags mark a vow and its payment. Ecclesiastes says it is better not to vow than to vow and not pay, so one should not vow ab initio. -/
namespace Talmud.EightyLoavesForTwoThanksOfferings
open Catalog

def paragraph10 : List String := ["רבינא", "איקלע", "לדמהוריא", "אמר", "ליה", "רב", "דימי", "בריה", "דרב", "הונא", "מדמהוריא", "לרבינא", "ולייתי", "בהמה", "ולימא", "הרי", "עלי", "ולייתי", "בהמה", "אחריתי", "ולייתי", "שמונים", "בהדה", "ולימא", "אי", "הך", "דקיימא", "תמורה", "היא", "הני", "תרתי", "תודות", "והא", "שמונים", "דתרוייהו", "ואי", "הך", "דקיימא", "תודה", "היא", "והא", "דאמרי", "עלי", "נמי", "ליהוי", "תודה", "והא", "שמונים", "דתרוייהו", "ואידך", "תהוי", "לאחריות"]
def paragraph11 : List String := ["אמר", "ליה", "התורה", "אמרה", "(קהלת", "ה,", "ד)", "טוב", "אשר", "לא", "תדור", "משתדור", "ולא", "תשלם", "ואת", "אמרת", "ליקום", "ולינדור", "בתחילה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev loaves (offerings : Nat) : Nat := 40 * offerings
abbrev better (vowed paid : Bool) := !vowed || paid

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "איקלע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 20).take 3 = ["ולייתי", "שמונים", "בהדה"]) ∧
    (loaves 2 = 80 ∧ loaves (n + 1) = loaves n + 40) := by
  refine ⟨by decide, ?_⟩
  unfold loaves
  omega

theorem consequence (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 59).take 7 = ["טוב", "אשר", "לא", "תדור", "משתדור", "ולא", "תשלם"]) ∧
    (better false p = true ∧ better true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EightyLoavesForTwoThanksOfferings
