import VerifiedTalmud.Catalog
/-! 76b:14–15. The flags mark Rabbi Meir’s view and that the animal was slaughtered. On his view it is prepared; Rabbi Shimon disagrees (both written in abbreviation and not linked). The flags mark that the source can be deflected and that it is a mishna. A mishna that can be deflected does not refute. -/
namespace Talmud.BloodPreparesTheSlaughteredAnimal
open Catalog

def paragraph14 : List String := ["א\"ל", "רבה", "הדורי", "אפירכי", "למה", "לך", "אותיב", "ממתני'", "נשחטה", "בהמה", "הוכשרו", "בדמיה", "דברי", "ר\"מ", "ר\"ש", "אומר", "לא", "הוכשרו"]
def paragraph15 : List String := ["א\"ל", "מתני'", "איכא", "לדחויי", "כדדחינן"]

def words : List String := paragraph14 ++ paragraph15
abbrev susceptible (meirView slaughtered : Bool) : Bool := meirView && slaughtered
abbrev refutationHolds (canDeflect fromMishna : Bool) : Bool := fromMishna && !canDeflect

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 3 = ["רבה", "הדורי", "אפירכי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 4 = ["נשחטה", "בהמה", "הוכשרו", "בדמיה"]) ∧
    (susceptible true true = true ∧ susceptible false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 20).take 3 = ["איכא", "לדחויי", "כדדחינן"]) ∧
    (refutationHolds true m = false ∧ refutationHolds false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BloodPreparesTheSlaughteredAnimal
