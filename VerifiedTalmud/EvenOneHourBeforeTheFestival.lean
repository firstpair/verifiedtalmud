import VerifiedTalmud.Catalog
/-! 20a:9. The flag marks the festival’s arrival, the number the hours of mourning observed. Even one hour suffices for the festival to cancel the seven days. A day of mourning certainly suffices; without the festival nothing is cancelled. Ravina is taken as Ravina (I). -/
namespace Talmud.EvenOneHourBeforeTheFestival
open Catalog

def words : List String := ["רבינא", "איקלע", "לסורא", "דפרת", "א\"ל", "רב", "חביבא", "לרבינא", "הלכתא", "מאי", "אמר", "ליה", "אפי'", "יום", "אחד", "ואפילו", "שעה", "אחת"]

abbrev cancelsMourning (festivalCame : Bool) (hoursObserved : Nat) : Bool := festivalCame && decide (hoursObserved ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 7).take 1 = ["לרבינא"]) else
  if p = «rav-haviva» then decide ((words.drop 5).take 2 = ["רב", "חביבא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 15).take 3 = ["ואפילו", "שעה", "אחת"]) ∧
    (cancelsMourning true 1 = true ∧ cancelsMourning true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 13).take 2 = ["יום", "אחד"]) ∧
    (cancelsMourning true 24 = true ∧ cancelsMourning false 24 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenOneHourBeforeTheFestival
