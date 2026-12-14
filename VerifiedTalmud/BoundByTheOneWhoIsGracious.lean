import VerifiedTalmud.Catalog
/-! 35a:27–29. The baraita lists them among erasable adjectives. The first flag of the oath model marks a proper name, the second an oath addressed to God himself. Abaye: the oath is by the One who is gracious, so it addresses God and binds although the word is erasable. -/
namespace Talmud.BoundByTheOneWhoIsGracious
open Catalog

def paragraph27 : List String := ["למימרא", "דחנון", "ורחום", "שמות", "נינהו", "ורמינהי", "יש", "שמות", "שנמחקין", "ויש", "שמות", "שאין", "נמחקין", "אלו", "הן", "שמות", "שאין", "נמחקין", "כגון", "אל", "אלהיך", "אלהים", "אלהיכם", "אהיה", "אשר", "אהיה", "אלף", "דלת", "ויוד", "הי", "שדי", "צבאות", "הרי", "אלו", "אין", "נמחקין"]
def paragraph28 : List String := ["אבל", "הגדול", "הגבור", "הנורא", "האדיר", "והחזק", "והאמיץ", "העזוז", "חנון", "ורחום", "ארך", "אפים", "ורב", "חסד", "הרי", "אלו", "נמחקין"]
def paragraph29 : List String := ["אמר", "אביי", "מתניתין", "במי", "שהוא", "חנון"]

def words : List String := paragraph27 ++ paragraph28 ++ paragraph29
abbrev mayErase (isName : Bool) : Bool := !isName
abbrev oathBinds (isName addressesGod : Bool) := isName || addressesGod

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 54).take 1 = ["אביי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 44).take 9 = ["חנון", "ורחום", "ארך", "אפים", "ורב", "חסד", "הרי", "אלו", "נמחקין"]) ∧
    (mayErase false = true ∧ oathBinds false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 53).take 6 = ["אמר", "אביי", "מתניתין", "במי", "שהוא", "חנון"]) ∧
    (oathBinds n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BoundByTheOneWhoIsGracious
