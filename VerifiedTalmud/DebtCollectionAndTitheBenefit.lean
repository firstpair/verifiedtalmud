import VerifiedTalmud.Catalog
/-! 44a:2–4. The tithe portion can reduce the outstanding debt only in the collection case. Compare the specific gain from using the tithe share, absent in seizure of the slave. Test only this ground of analogy. -/
namespace Talmud.DebtCollectionAndTitheBenefit
open Catalog

def paragraph2 : List String := ["ת\"ר", "גבאו", "בחובו", "או", "שלקחו", "סיקריקון", "לא", "יצא", "לחירות", "ובחובו", "לא"]
def paragraph3 : List String := ["ורמינהי", "הרי", "שאנסו", "בית", "המלך", "גורנו", "אם", "בחובו", "חייב", "לעשר", "אם", "באנפרות", "פטור", "מלעשר"]
def paragraph4 : List String := ["שאני", "התם", "דקא", "משתרשי", "ליה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev profit (debt sparedTithe : Bool) := debt && sparedTithe
abbrev analogy (grain slave : Bool) := grain == slave

theorem textualCase (d : Bool) :
    ((words.drop 17).take 8 = ["אם", "בחובו", "חייב", "לעשר", "אם", "באנפרות", "פטור", "מלעשר"]) ∧
    (profit d true = d ∧ profit d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 1).take 8 = ["גבאו", "בחובו", "או", "שלקחו", "סיקריקון", "לא", "יצא", "לחירות"] ∧
     (words.drop 25).take 5 = ["שאני", "התם", "דקא", "משתרשי", "ליה"]) ∧
    (analogy (profit d true) (profit d false) = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DebtCollectionAndTitheBenefit
