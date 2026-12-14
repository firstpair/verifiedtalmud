import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 68b:11–13. A true flag selects the first view. The suggestion is that the views differ on whether rights may be renounced back and forth. Both views deny renouncing back and forth. They differ on whether an inadvertent act was penalized on account of a deliberate one. Rav Ashi instead ties the dispute of Rav and Shmuel to an earlier tannaitic one. -/
namespace Talmud.InadvertentRenunciationPenalty
open Catalog

def paragraph11 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "מבטלין", "וחוזרין", "ומבטלין", "ומר", "סבר", "אין", "מבטלין", "וחוזרין", "ומבטלין"]
def paragraph12 : List String := ["אמר", "רב", "אחא", "בר", "תחליפא", "משמיה", "דרבא", "לא", "דכ\"ע", "אין", "מבטלין", "וחוזרין", "ומבטלין", "והכא", "בקנסו", "שוגג", "אטו", "מזיד", "קא", "מיפלגי", "מ\"ס", "קנסו", "שוגג", "אטו", "מזיד", "ומר", "סבר", "לא", "קנסו", "שוגג", "אטו", "מזיד"]
def paragraph13 : List String := ["רב", "אשי", "אמר", "רב", "ושמואל", "בפלוגתא", "דר\"א", "ורבנן", "קא", "מיפלגי:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev suggested (first : Bool) := first
abbrev mayRenounceAgain (_first : Bool) := false
abbrev penalized (first : Bool) := first

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-tahlifa» then decide ((words.drop 16).take 4 = ["רב", "אחא", "בר", "תחליפא"]) else
  if p = «rava» then decide ((words.drop 21).take 1 = ["דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 47).take 2 = ["רב", "אשי"]) else
  if p = «rav» then decide ((words.drop 50).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 51).take 2 = ["ושמואל", "בפלוגתא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-aha-b-tahlifa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 11 = ["דמר", "סבר", "מבטלין", "וחוזרין", "ומבטלין", "ומר", "סבר", "אין", "מבטלין", "וחוזרין", "ומבטלין"]) ∧
    (suggested f ≠ mayRenounceAgain f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-aha-b-tahlifa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 11 = ["אין", "מבטלין", "וחוזרין", "ומבטלין", "והכא", "בקנסו", "שוגג", "אטו", "מזיד", "קא", "מיפלגי"]) ∧
    (mayRenounceAgain v = false ∧ (penalized v = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.InadvertentRenunciationPenalty
