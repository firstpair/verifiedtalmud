import VerifiedTalmud.Catalog
/-! 17b:6–8. The flags mark a corpse found exactly between two towns and that human measurement can be precise; the number counts the heifers brought. Both towns bring heifers, two in all; otherwise only the nearest town brings one. The mishna writes the name ר"א, and the Gemara spells it out as Rabbi Eliezer. The proof suggests he holds that measurement by human hands can be exact; without that, an exact tie would not count and one heifer would be brought. -/
namespace Talmud.HeiferExactlyBetweenTwoTowns
open Catalog

def paragraph6 : List String := ["ת\"ש", "נמצא", "מכוון", "בין", "שתי", "עיירות", "שתיהן", "מביאות", "שתי", "עגלות", "דברי", "ר\"א", "מ\"ט"]
def paragraph7 : List String := ["לאו", "משום", "דקסבר", "בידי", "אדם", "אפשר", "לצמצם", "וקרובה", "ואפילו", "קרובות"]
def paragraph8 : List String := ["לא", "ר'", "אליעזר"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev heifersBrought (exactlyBetween precisionPossible : Bool) : Nat := if exactlyBetween && precisionPossible then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 23).take 3 = ["לא", "ר'", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 4 = ["שתיהן", "מביאות", "שתי", "עגלות"]) ∧
    (heifersBrought true true = 2 ∧ heifersBrought false p = 1) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 4 = ["בידי", "אדם", "אפשר", "לצמצם"]) ∧
    (heifersBrought true false = 1 ∧ heifersBrought true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeiferExactlyBetweenTwoTowns
