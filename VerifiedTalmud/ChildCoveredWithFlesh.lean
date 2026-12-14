import VerifiedTalmud.Catalog
/-! 137b:4. The first flag marks that he does not look circumcised when erect, the second a child covered with flesh. Rabban Shimon ben Gamliel of the baraita is taken as rabban-shimon-b-gamliel-(ii). If he looks circumcised he need not be circumcised again. -/
namespace Talmud.ChildCoveredWithFlesh
open Catalog

def words : List String := ["במתניתא", "תנא", "רשב\"ג", "אומר", "קטן", "המסורבל", "בבשר", "רואין", "אותו", "כל", "זמן", "שמתקשה", "ואינו", "נראה", "מהול", "צריך", "למולו", "ואם", "לאו", "אינו", "צריך", "למולו"]

abbrev mustCircumcise (looksUncircumcised coveredWithFlesh : Bool) : Bool := coveredWithFlesh && looksUncircumcised

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 8 = ["כל", "זמן", "שמתקשה", "ואינו", "נראה", "מהול", "צריך", "למולו"]) ∧
    (mustCircumcise true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 17).take 5 = ["ואם", "לאו", "אינו", "צריך", "למולו"]) ∧
    (mustCircumcise false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ChildCoveredWithFlesh
