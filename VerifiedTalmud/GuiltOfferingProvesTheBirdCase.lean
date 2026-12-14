import VerifiedTalmud.Catalog
/-! 67a:4–6. There only the designation changed, not the location, while the bird burnt offering below the red line changed both; the flags mark a changed designation and a changed location. The ר"א of this baraita is Rabbi Eliezer, as in the mishna (Zevachim 66b) and the English. That offering changed its designation and location but not its procedure, while the bird offering changed its procedure as well; the flags mark a changed location and a changed procedure. -/
namespace Talmud.GuiltOfferingProvesTheBirdCase
open Catalog

def paragraph4 : List String := ["אמר", "לו", "רבי", "יהושע", "לא", "אם", "אמרת", "באשם", "שאם.", "שינה", "את", "שמו", "לא", "שינה", "את", "מקומו", "תאמר", "בעולה", "ששינה", "את", "שמה", "ושינה", "את", "מקומה"]
def paragraph5 : List String := ["אמר", "לו", "ר\"א", "אשם", "ששחטו", "בדרום", "לשם", "שלמים", "יוכיח", "ששינה", "את", "שמו", "ושינה", "את", "מקומו", "ומועלין", "בו", "אף", "אתה", "אל", "תתמה", "על", "העולה", "שאע\"פ", "ששינה", "את", "שמה", "ושינה", "את", "מקומה", "מועלין", "בה"]
def paragraph6 : List String := ["א\"ל", "ר'", "יהושע", "לא", "אם", "אמרת", "באשם", "ששינה", "את", "שמו", "ושינה", "את", "מקומו", "ולא", "שינה", "את", "מעשיו", "תאמר", "בעולה", "ששינה", "את", "שמה", "ואת", "מעשיה", "ושינה", "את", "מקומה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev distinguishes (nameChanged placeChanged : Bool) : Bool := nameChanged && placeChanged
abbrev distinguishesProcedure (placeChanged procedureChanged : Bool) : Bool := placeChanged && procedureChanged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 2 = ["רבי", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 26).take 1 = ["ר\"א"]) else
  false

theorem textualCase (n p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 4 = ["לא", "שינה", "את", "מקומו"]) ∧
    (distinguishes n p = true ↔ n = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases p <;> decide

theorem consequence (p m : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 69).take 4 = ["ולא", "שינה", "את", "מעשיו"]) ∧
    (distinguishesProcedure p m = true ↔ p = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.GuiltOfferingProvesTheBirdCase
