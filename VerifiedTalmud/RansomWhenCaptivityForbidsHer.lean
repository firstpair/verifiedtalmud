import VerifiedTalmud.Catalog
/-! 52a:1. The first flag marks that the captivity itself forbids her to him, as with a priest’s wife, the second that another prohibition forbids her; when only the captivity does, he must redeem her. If another prohibition causes her to be forbidden (second flag), such as a mamzeret married to an Israelite, he need not redeem her, whether or not captivity also forbids her. -/
namespace Talmud.RansomWhenCaptivityForbidsHer
open Catalog

def words : List String := ["ממזרת", "ונתינה", "לישראל", "אינו", "חייב", "לפדותה", "שאין", "אני", "קורא", "בה", "ואותבינך", "לי", "לאנתו", "רבא", "אמר", "כל", "שאיסור", "שבייה", "גורם", "לה", "חייב", "לפדותה", "איסור", "דבר", "אחר", "גורם", "לה", "אינו", "חייב", "לפדותה"]

abbrev mustRedeem (captivityForbids otherCauseForbids : Bool) := captivityForbids && !otherCauseForbids

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["כל", "שאיסור", "שבייה", "גורם", "לה", "חייב", "לפדותה"]) ∧
    (mustRedeem true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 8 = ["איסור", "דבר", "אחר", "גורם", "לה", "אינו", "חייב", "לפדותה"]) ∧
    (mustRedeem c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RansomWhenCaptivityForbidsHer
