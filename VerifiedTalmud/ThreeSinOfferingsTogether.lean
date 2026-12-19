import VerifiedTalmud.Catalog
/-! 40b:10. Three. Together. -/
namespace Talmud.ThreeSinOfferingsTogether
open Catalog

def words : List String := ["מיתיבי", "השוחט", "חטאת", "בשבת", "בחוץ", "לעבודת", "כוכבים", "חייב", "שלש", "חטאות", "ואוקמינן", "בחטאת", "העוף", "ובחצי", "קנה", "פגום", "טעמא", "דחטאת", "העוף", "הוא", "דכולהו", "בהדי", "הדדי", "קאתיין"]

abbrev three5664 : Nat := 3

theorem textualCase  :
    ((words.drop 7).take 3 = ["חייב", "שלש", "חטאות"]) ∧
    (three5664 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["דכולהו", "בהדי", "הדדי", "קאתיין"]) ∧
    (three5664 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeSinOfferingsTogether
