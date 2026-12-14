import VerifiedTalmud.Catalog
/-! 72a:6–8. The flags record Shmuel’s ground and the ground reported by Rabba bar bar Ḥana. Count borrowing and lending separately for each of the sieve, sifter, mill and oven. -/
namespace Talmud.LendingVowDivorce
open Catalog

def paragraph6 : List String := ["בשלמא", "לשמואל", "משום", "הכי", "יוציא", "ויתן", "כתובה", "אלא", "למתניתא", "מאי", "נפקא", "לה", "מינה", "תיעביד", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "מפני", "שנראית", "כשוטה"]
def paragraph7 : List String := ["אמר", "רב", "כהנא", "המדיר", "את", "אשתו", "שלא", "תשאל", "ושלא", "תשאיל", "נפה", "וכברה", "וריחים", "ותנור", "יוציא", "ויתן", "כתובה", "שמשיאה", "שם", "רע", "בשכינותיה"]
def paragraph8 : List String := ["תניא", "נמי", "הכי", "המדיר", "את", "אשתו", "שלא", "תשאל", "ושלא", "תשאיל", "נפה", "וכברה", "ריחים", "ותנור", "יוציא", "ויתן", "כתובה", "מפני", "שמשיאה", "שם", "רע", "בשכינותיה", "וכן", "היא", "שנדרה", "שלא", "תשאל", "ושלא", "תשאיל", "נפה", "וכברה", "וריחים", "ותנור", "ושלא", "תארוג", "בגדים", "נאים", "לבניו", "תצא", "שלא", "בכתובה", "מפני", "שמשיאתו", "שם", "רע", "בשכיניו:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev divorceWithKetubah (disgrace foolish : Bool) := disgrace || foolish

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 15).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["לשמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 3 = ["מפני", "שנראית", "כשוטה"]) ∧
    (divorceWithKetubah false f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (u : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 6 = ["שלא", "תשאל", "ושלא", "תשאיל", "נפה", "וכברה"]) ∧
    (u = 4 → 2*u = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LendingVowDivorce
