import VerifiedTalmud.Catalog
/-! 14b:9–10. The flags mark being clothed with a spirit and the word “royalty”. “Esther clothed herself in royalty”, not in royal garments: she was clothed with the holy spirit, as “the spirit clothed Amasai”. Two: the hornet, Deborah, who sent for Barak, and the marten, Huldah, who said “the man” and not “the king”. The text names them only by these epithets, so they are not linked. -/
namespace Talmud.HornetAndMarten
open Catalog

def paragraph9 : List String := ["אסתר", "דכתיב", "(אסתר", "ה,", "א)", "ויהי", "ביום", "השלישי", "ותלבש", "אסתר", "מלכות", "בגדי", "מלכות", "מיבעי", "ליה", "אלא", "שלבשתה", "רוח", "הקדש", "כתיב", "הכא", "ותלבש", "וכתיב", "התם", "(דברי", "הימים", "א", "יב,", "יט)", "ורוח", "לבשה", "את", "עמשי", "וגו'"]
def paragraph10 : List String := ["אמר", "רב", "נחמן", "לא", "יאה", "יהירותא", "לנשי", "תרתי", "נשי", "יהירן", "הויין", "וסניין", "שמייהו", "חדא", "שמה", "זיבורתא", "וחדא", "שמה", "כרכושתא", "זיבורתא", "כתיב", "בה", "(שופטים", "ד,", "ו)", "ותשלח", "ותקרא", "לברק", "ואילו", "איהי", "לא", "אזלה", "לגביה", "כרכושתא", "כתיב", "בה", "(מלכים", "ב", "כב,", "טו)", "אמרו", "לאיש", "ולא", "אמרה", "אמרו", "למלך"]

def words : List String := paragraph9 ++ paragraph10
abbrev prophetess (clothedInSpirit royalty : Bool) := clothedInSpirit && royalty
abbrev haughty (hornet marten : Nat) : Nat := hornet + marten

def inPassage (p : Person) : Bool :=
  if p = «esther» then decide ((words.drop 8).take 2 = ["ותלבש", "אסתר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 34).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «esther» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 4 = ["אלא", "שלבשתה", "רוח", "הקדש"]) ∧
    (prophetess true true = true ∧ prophetess false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Nat) :
    (inPassage «esther» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 41).take 4 = ["תרתי", "נשי", "יהירן", "הויין"]) ∧
    (haughty 1 1 = 2 ∧ haughty n 0 = n) := by
  refine ⟨by decide, ?_⟩
  unfold haughty
  omega

end Talmud.HornetAndMarten
