import VerifiedTalmud.Catalog
/-! 72a:7. The flags record that he cut part of the organs outside the courtyard and finished inside. The flags record that part of the cut was outside and the view that slaughter is in effect throughout. Rav Gamda’s case removes the difficulty. -/
namespace Talmud.ThiefWhoFinishedSlaughterInside
open Catalog

def words : List String := ["אלא", "קשיא", "א\"ל", "הכי", "אמר", "רב", "גמדא", "משמיה", "דרבא", "כגון", "ששחט", "מקצת", "סימנין", "בחוץ", "וגמרן", "בפנים"]

abbrev payFourfold (startedOutside finishedInside : Bool) := startedOutside && finishedInside
abbrev mishnaFits (partOutside throughoutView : Bool) := !throughoutView || partOutside

def inPassage (p : Person) : Bool :=
  if p = «rav-gamda» then decide ((words.drop 5).take 3 = ["רב", "גמדא", "משמיה"]) else
  if p = «rava» then decide ((words.drop 7).take 3 = ["משמיה", "דרבא", "כגון"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rav-gamda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 6 = ["ששחט", "מקצת", "סימנין", "בחוץ", "וגמרן", "בפנים"]) ∧
    (payFourfold s f = true ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-gamda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אלא", "קשיא"]) ∧
    (mishnaFits p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThiefWhoFinishedSlaughterInside
