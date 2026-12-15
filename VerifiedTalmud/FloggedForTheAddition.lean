import VerifiedTalmud.Catalog
/-! 3b:1. The first flag marks labor during the added period before the Sabbatical Year, the second a teaching that exempts it. One might think he is flogged for the addition. The flags are as before. A teaching exempts him from lashes; Rav Dimi does not know which teaching or which addition. -/
namespace Talmud.FloggedForTheAddition
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "יכול", "ילקה", "על", "התוספת", "ונסיב", "לה", "תלמודא", "לפטורא", "ולא", "ידענא", "מאי", "תלמודא", "ומאי", "תוספת"]

abbrev lashed (forAddition exemptingTeaching : Bool) : Bool := forAddition && !exemptingTeaching

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 0).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 5).take 4 = ["יכול", "ילקה", "על", "התוספת"]) ∧
    (lashed true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 9).take 4 = ["ונסיב", "לה", "תלמודא", "לפטורא"]) ∧
    (lashed a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FloggedForTheAddition
