import VerifiedTalmud.Catalog
/-! 7a:7–8. The first flag marks a kosher sire. He reads the verse as adding the case of a non-kosher sire. -/
namespace Talmud.SireOfAPermittedLamb
open Catalog

def paragraph7 : List String := ["יכול", "אפילו", "עבורו", "מן", "הטמא", "ת\"ל", "(דברים", "יד,", "ד)", "שה", "כשבים", "ושה", "עזים", "עד", "שיהא", "אביו", "כבש", "ואמו", "כבשה", "דברי", "ר'", "יהושע"]
def paragraph8 : List String := ["ר'", "אליעזר", "אומר", "לא", "בא", "הכתוב", "להתיר", "את", "המותר", "אלא", "להוסיף", "על", "המותר", "ואיזה", "זה", "טמא", "הנולד", "מן", "הטהור", "ועבורו", "מן", "הטמא", "או", "אינו", "אלא", "עבורו", "מן", "הטהור", "תלמוד", "לומר", "שור", "שה", "כשבים", "ושה", "עזים", "מכל", "מקום"]

def words : List String := paragraph7 ++ paragraph8
abbrev permitted (sireKosher followsEliezer : Bool) := sireKosher || followsEliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 19).take 3 = ["דברי", "ר'", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 5 = ["ר'", "אליעזר", "אומר", "לא", "בא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 6 = ["עד", "שיהא", "אביו", "כבש", "ואמו", "כבשה"]) ∧
    (permitted s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 10 = ["לא", "בא", "הכתוב", "להתיר", "את", "המותר", "אלא", "להוסיף", "על", "המותר"]) ∧
    (permitted s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SireOfAPermittedLamb
