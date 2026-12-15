import VerifiedTalmud.Catalog
/-! 111a:9–10. He violates five prohibitions and one positive commandment, six in all. The first flag marks commandments in force at the same time, the second Rav Ḥisda’s reading that they are counted by the category of wages. Rav Ḥisda says they are merely the name of wages: the list belongs to withholding wages, not to one moment. -/
namespace Talmud.WithheldWagesFivePlusOne
open Catalog

def paragraph9 : List String := ["מכאן", "אמרו", "כל", "הכובש", "שכר", "שכיר", "עובר", "בה'", "שמות", "הללו", "ועשה", "משום", "(ויקרא", "יט,", "יג)", "בל", "תעשוק", "את", "ריעך", "ומשום", "(ויקרא", "יט,", "יג)", "בל", "תגזול", "ומשום", "(דברים", "כד,", "יד)", "בל", "תעשוק", "שכיר", "עני", "ומשום", "(ויקרא", "יט,", "יג)", "בל", "תלין", "ומשום", "(דברים", "כד,", "טו)", "ביומו", "תתן", "שכרו", "ומשום", "(דברים", "כד,", "טו)", "לא", "תבא", "עליו", "השמש"]
def paragraph10 : List String := ["הני", "דאיכא", "ביממא", "ליכא", "בליליא", "דאיכא", "בליליא", "ליכא", "ביממא", "אמר", "רב", "חסדא", "שם", "שכירות", "בעלמא"]

def words : List String := paragraph9 ++ paragraph10
abbrev violations (negatives positives : Nat) : Nat := negatives + positives
abbrev allApply (sameTime categoryOfWages : Bool) : Bool := sameTime || categoryOfWages

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 63).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 5 = ["עובר", "בה'", "שמות", "הללו", "ועשה"]) ∧
    (violations 5 1 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 63).take 6 = ["אמר", "רב", "חסדא", "שם", "שכירות", "בעלמא"]) ∧
    (allApply false true = true ∧ allApply false false = false ∧ allApply true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WithheldWagesFivePlusOne
