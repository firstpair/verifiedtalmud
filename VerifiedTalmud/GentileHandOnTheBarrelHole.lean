import VerifiedTalmud.Catalog
/-! 59b:5. The first flag marks wine level with the hole, the second the gentile’s hand on it. A gentile jumped up and put his hand over the hole of a leaking barrel. Rav Pappa ruled that all the wine level with the hole is forbidden, and the wine below it is permitted. -/
namespace Talmud.GentileHandOnTheBarrelHole
open Catalog

def words : List String := ["ההיא", "חביתא", "דחמרא", "דאישתקיל", "לברזא", "אתא", "עובד", "כוכבים", "אידרי", "אנח", "ידיה", "עילויה", "אמר", "רב", "פפא", "כל", "דלהדי", "ברזא", "חמרא", "אסיר"]

abbrev wineForbidden (oppositeHole gentileTouched : Bool) : Bool := oppositeHole && gentileTouched
abbrev ruler : Person := «rav-pappa»

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 12).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 3 = ["אנח", "ידיה", "עילויה"]) ∧
    (wineForbidden true true = true ∧ wineForbidden o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 15).take 5 = ["כל", "דלהדי", "ברזא", "חמרא", "אסיר"]) ∧
    (ruler = «rav-pappa» ∧ wineForbidden false true = false ∧ wineForbidden true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileHandOnTheBarrelHole
