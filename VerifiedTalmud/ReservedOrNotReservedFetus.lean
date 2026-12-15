import VerifiedTalmud.Catalog
/-! 25b:5–6. The first flag marks the Rabbis’ view, the second that the owner reserved the fetus. Rabbi Yosei holds that a reservation is not effective, the Rabbis that it is. Rabbi Yosei is left unnamed, since the Hebrew does not say which Rabbi Yosei. The first flag marks that the mother is a maidservant, the second that the verse “the wife and her children shall be her master’s” applies. Rabbi Yoḥanan says everyone holds a reservation is effective, and here the verse is the reason. -/
namespace Talmud.ReservedOrNotReservedFetus
open Catalog

def paragraph5 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דרבי", "יוסי", "סבר", "שיירו", "אינו", "משוייר", "ורבנן", "סברי", "משוייר"]
def paragraph6 : List String := ["אמר", "לך", "ר'", "יוחנן", "דכולי", "עלמא", "שיירו", "משוייר", "והכא", "היינו", "טעמא", "דאמר", "קרא", "האשה", "וילדיה", "תהיה", "לאדוניה"]

def words : List String := paragraph5 ++ paragraph6
abbrev keepsReservation (rabbisView reserved : Bool) : Bool := rabbisView && reserved
abbrev childToMaster (slaveMother verseApplies : Bool) : Bool := slaveMother && verseApplies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 9 = ["דרבי", "יוסי", "סבר", "שיירו", "אינו", "משוייר", "ורבנן", "סברי", "משוייר"]) ∧
    (keepsReservation false r = false ∧ (keepsReservation true r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (m v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 4 = ["האשה", "וילדיה", "תהיה", "לאדוניה"]) ∧
    (childToMaster m v = true ↔ m = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases v <;> decide

end Talmud.ReservedOrNotReservedFetus
