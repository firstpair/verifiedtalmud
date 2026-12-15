import VerifiedTalmud.Catalog
/-! 45b:8–10. The baraita sells one gold dinar for twenty-five silver dinars; the number counts gold dinars. The first flag says he promised coins from the new purse, the second that he pays from it. Rav Ashi reads it as “as they are”: having promised the new purse he cannot pay from the old one even if those coins are better. -/
namespace Talmud.GoldDinarForSilverAsTheyAre
open Catalog

def paragraph8 : List String := ["אלא", "מאי", "בדמים", "אי", "הכי", "אימא", "רישא", "הזהב", "קונה", "את", "הכסף", "כיצד", "מכר", "לו", "דינר", "של", "זהב", "בעשרים", "וחמשה", "דינר", "של", "כסף", "כיון", "שמשך", "את", "הזהב", "נקנה", "כסף", "בכל", "מקום", "שהוא"]
def paragraph9 : List String := ["אי", "אמרת", "בשלמא", "בחליפין", "היינו", "דקתני", "נקנה", "כסף", "בכל", "מקום", "שהוא", "אלא", "אי", "אמרת", "בדמים", "האי", "נקנה", "כסף", "בכל", "מקום", "שהוא", "נתחייב", "גברא", "מיבעי", "ליה"]
def paragraph10 : List String := ["אמר", "רב", "אשי", "לעולם", "בדמים", "ומאי", "בכל", "מקום", "שהוא", "כמות", "שהוא", "כדאמר", "ליה", "אי", "אמר", "ליה", "מארנקי", "חדשה", "יהבינא", "לך", "לא", "מצי", "יהיב", "ליה", "מארנקי", "ישנה", "אע\"ג", "דעדיפי", "מינייהו", "מ\"ט", "דאמר", "ליה", "לישנן", "קא", "בעינא", "להו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev silverFor (goldDinars : Nat) : Nat := 25 * goldDinars
abbrev mayPay (promisedNewPurse paysFromNewPurse : Bool) : Bool := !promisedNewPurse || paysFromNewPurse

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 56).take 5 = ["אמר", "רב", "אשי", "לעולם", "בדמים"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 12).take 10 = ["מכר", "לו", "דינר", "של", "זהב", "בעשרים", "וחמשה", "דינר", "של", "כסף"]) ∧
    (silverFor g = 25 * g ∧ silverFor 1 = 25) := by
  refine ⟨by decide, ?_⟩
  unfold silverFor
  omega

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 69).take 13 = ["אי", "אמר", "ליה", "מארנקי", "חדשה", "יהבינא", "לך", "לא", "מצי", "יהיב", "ליה", "מארנקי", "ישנה"]) ∧
    (mayPay true false = false ∧ mayPay false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GoldDinarForSilverAsTheyAre
