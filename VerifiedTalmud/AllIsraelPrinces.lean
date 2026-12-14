import VerifiedTalmud.Catalog
/-! 113b:11–12. A true flag marks an item fit for the debtor. Only what is unfit is sold. The abbreviated first name in his list is not encoded here. -/
namespace Talmud.AllIsraelPrinces
open Catalog

def paragraph11 : List String := ["וממאי", "דכי", "קאמר", "רשב\"ג", "זבוני", "לגמרי", "קאמר", "דלמא", "הכי", "קאמר", "עד", "שלשים", "יום", "הדר", "ליה", "בעיניה", "מכאן", "ואילך", "מיהדר", "ליה", "למאי", "דחזי", "ליה", "ומזבנינן", "מאי", "דלא", "חזי", "ליה"]
def paragraph12 : List String := ["אי", "סלקא", "דעתך", "אית", "ליה", "לרשב\"ג", "האי", "סברא", "ליכא", "מידי", "דלא", "חזי", "ליה", "דאמר", "אביי", "רשב\"ג", "ורבי", "שמעון", "ורבי", "ישמעאל", "ורבי", "עקיבא", "כולהו", "סבירא", "להו", "כל", "ישראל", "בני", "מלכים", "הן"]

def words : List String := paragraph11 ++ paragraph12
abbrev sold (fitForHim : Bool) := !fitForHim
abbrev holds (p : Person) : Bool := decide (p = «shimon-bar-yochai» ∨ p = «rabbi-yishmael-b-elisha» ∨ p = «rabbi-akiva»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 42).take 1 = ["אביי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 44).take 2 = ["ורבי", "שמעון"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 46).take 2 = ["ורבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 48).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 10 = ["מיהדר", "ליה", "למאי", "דחזי", "ליה", "ומזבנינן", "מאי", "דלא", "חזי", "ליה"]) ∧
    (sold f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 50).take 8 = ["כולהו", "סבירא", "להו", "כל", "ישראל", "בני", "מלכים", "הן"]) ∧
    (holds «shimon-bar-yochai» = true ∧ holds «rabbi-yishmael-b-elisha» = true ∧ holds «rabbi-akiva» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllIsraelPrinces
