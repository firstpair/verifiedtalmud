import VerifiedTalmud.Catalog
/-! 53a:7–9. The first flag marks the risk of an orphan animal, the second that an announcement can prevent it. As in Temple times, an announcement solves it, so it does not block tithing. The first flag marks that the Temple stands, the second the concern for a mishap. Rabba: animal tithe is not separated today for fear of a mishap with consecrated animals. -/
namespace Talmud.AnimalTitheNotTodayForFearOfMishap
open Catalog

def paragraph7 : List String := ["בפני", "הבית", "ושלא", "בפני", "הבית:", "אי", "הכי", "אפי'", "האידנא", "נמי", "כדרב", "הונא", "דאמר", "רב", "הונא", "גזירה", "משום", "יתום"]
def paragraph8 : List String := ["אי", "הכי", "מעיקרא", "נמי", "לא", "אלא", "אפשר", "בהכרזה", "הכא", "נמי", "אפשר", "בהכרזה"]
def paragraph9 : List String := ["אלא", "אמר", "רבה", "משום", "תקלה", "ומנא", "תימרא", "דחיישינן", "לתקלה", "דתנן", "אין", "מקדישין", "ואין", "מעריכין", "ואין", "מחרימין", "בזמן", "הזה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev orphanBlocks (orphanRisk announcementPossible : Bool) : Bool := orphanRisk && !announcementPossible
abbrev tithedToday (templeStands mishapConcern : Bool) : Bool := templeStands || !mishapConcern

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 12).take 3 = ["דאמר", "רב", "הונא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 30).take 3 = ["אלא", "אמר", "רבה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 26).take 4 = ["הכא", "נמי", "אפשר", "בהכרזה"]) ∧
    (orphanBlocks o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 30).take 5 = ["אלא", "אמר", "רבה", "משום", "תקלה"]) ∧
    (tithedToday false true = false ∧ tithedToday true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AnimalTitheNotTodayForFearOfMishap
