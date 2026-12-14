import VerifiedTalmud.Catalog
/-! 77a:8. Thirty days after the Festival, if he has not returned. They did not, because the halakha does not follow Rabbi. The model records only the condition itself: if he returned, the bill never takes effect, however many days pass. -/
namespace Talmud.ThirtyDaysAfterTheFestival
open Catalog

def words : List String := ["תניא", "רבי", "אומר", "לאחר", "הרגל", "שלשים", "יום", "נפק", "ר'", "חייא", "דרשה", "משמיה", "דרבי", "וקלסוה", "משמיה", "דרבים", "ולא", "קלסוה", "אלמא", "לית", "הילכתא", "כוותיה:"]

abbrev billTakesEffect (daysAfterFestival : Nat) (returned : Bool) : Bool := !returned && decide (30 ≤ daysAfterFestival)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 9).take 1 = ["חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 6 = ["רבי", "אומר", "לאחר", "הרגל", "שלשים", "יום"]) ∧
    (billTakesEffect 30 false = true ∧ billTakesEffect 29 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 14).take 4 = ["משמיה", "דרבים", "ולא", "קלסוה"]) ∧
    (billTakesEffect 45 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirtyDaysAfterTheFestival
