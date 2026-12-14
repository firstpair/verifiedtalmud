import VerifiedTalmud.Catalog
/-! 174b:7. The first flag adopts the view that is concerned about bundles of money left for payment. The second marks a gentile creditor who claims from the guarantor first. The report in Rava’s name limits even the stricter view. Avimi of Hagronya, who transmits it, has no catalog entry and is not modeled. -/
namespace Talmud.GentileCreditorBundles
open Catalog

def words : List String := ["ההוא", "ערבא", "דעובד", "כוכבים", "דפרעיה", "לעובד", "כוכבים", "מקמי", "דלתבעינהו", "ליתמי", "א\"ל", "רב", "מרדכי", "לרב", "אשי", "הכי", "אמר", "אבימי", "מהגרוניא", "משמיה", "דרבא", "אפילו", "למ\"ד", "חיישינן", "לצררי", "ה\"מ", "ישראל", "אבל", "עובד", "כוכבים", "כיון", "דבתר", "ערבא", "אזיל", "לא", "חיישינן", "לצררי"]

abbrev suspected (concerned gentile : Bool) := concerned && !gentile

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 12).take 1 = ["מרדכי"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 2 = ["לרב", "אשי"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["דרבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 7 = ["כיון", "דבתר", "ערבא", "אזיל", "לא", "חיישינן", "לצררי"]) ∧
    (suspected c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c g : Bool) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 2 = ["חיישינן", "לצררי"]) ∧
    (suspected c g = true ↔ c = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

end Talmud.GentileCreditorBundles
