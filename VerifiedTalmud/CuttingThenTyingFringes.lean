import VerifiedTalmud.Catalog
/-! 11a:14–15. Fringes cast on two corners at once and then cut are fit; if that means tying then cutting, cutting would count as making, against Shmuel. The flags mark cutting first and that principle. It means he cut and then tied, which is fit without the principle. -/
namespace Talmud.CuttingThenTyingFringes
open Catalog

def paragraph14 : List String := ["וסבר", "שמואל", "לא", "אמרינן", "פסיקתן", "זו", "היא", "עשייתן", "והא", "תני", "שמואל", "משום", "ר'", "חייא", "הטיל", "לשני", "קרנות", "בבת", "אחת", "ואחר", "כך", "פסק", "ראשי", "חוטין", "שלהן", "כשרין", "מאי", "לאו", "שקושר", "ואח\"כ", "פוסק", "לא", "שפוסק", "ואח\"כ", "קושר"]
def paragraph15 : List String := ["פוסק", "ואחר", "כך", "קושר", "מאי", "למימרא", "מהו", "דתימא"]

def words : List String := paragraph14 ++ paragraph15
abbrev fitStrands (cutBeforeTie cuttingIsMaking : Bool) : Bool := cutBeforeTie || cuttingIsMaking

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["וסבר", "שמואל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 11).take 3 = ["משום", "ר'", "חייא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 14).take 5 = ["הטיל", "לשני", "קרנות", "בבת", "אחת"]) ∧
    (fitStrands false true = true ∧ fitStrands false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 35).take 4 = ["פוסק", "ואחר", "כך", "קושר"]) ∧
    (fitStrands true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CuttingThenTyingFringes
