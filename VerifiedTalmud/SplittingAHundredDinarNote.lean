import VerifiedTalmud.Catalog
/-! 172a:8–9. The numbers are the note’s face value and the amount asked. Rav Ashi says the court will not rewrite a hundred-dinar note as fifty. The first flag says the debt was repaid against a receipt, the second that the note was rewritten. The debtor may have repaid and taken a receipt; a new note could then be collected again. -/
namespace Talmud.SplittingAHundredDinarNote
open Catalog

def paragraph8 : List String := ["אמר", "רב", "אשי", "האי", "מאן", "דנקיט", "שטרא", "בר", "מאה", "זוזי", "ואמר", "שוונהי", "ניהלי", "חד", "בר", "חמשין", "לא", "משוינא", "ליה"]
def paragraph9 : List String := ["מ\"ט", "אמרינן", "האי", "מיפרע", "פרעיה", "ואמר", "ליה", "הב", "לי", "שטראי", "ואמר", "ליה", "אירכס", "לי", "וכתיב", "ליה", "תברא", "ומפיק", "ליה", "האי", "ואמר", "ליה", "האי", "אחרינא", "הוא:"]

def words : List String := paragraph8 ++ paragraph9
abbrev courtRewrites (face requested : Nat) : Bool := requested == face
abbrev doubleCollection (repaidWithReceipt rewritten : Bool) : Bool := repaidWithReceipt && rewritten

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 4 = ["שטרא", "בר", "מאה", "זוזי"]) ∧
    (courtRewrites 100 50 = false ∧ courtRewrites 100 100 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 33).take 3 = ["וכתיב", "ליה", "תברא"]) ∧
    (doubleCollection true r = r ∧ doubleCollection false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SplittingAHundredDinarNote
