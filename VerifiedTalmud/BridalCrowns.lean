import VerifiedTalmud.Catalog
/-! Sotah 49a:12–14. Distinguish the wording of successive decrees. The ruler identifies the period, not the issuer. -/
namespace Talmud.BridalCrowns
open Catalog

def grooms : List String := ["עטרות", "חתנים"]
def brides : List String := ["עטרות", "כלות"]
def greek : List String := ["ושלא", "ילמד", "אדם", "את", "בנו", "יוונית"]
def litter : List String := ["תצא", "הכלה", "באפריון", "בתוך", "העיר", "ורבותינו"]

def decree (period : Person) (subject : List String) :=
  period = «titus» ∧ (subject = brides ∨ subject = greek)
theorem crowns : grooms.take 1 = brides.take 1 ∧ grooms ≠ brides ∧ ¬ decree «titus» grooms := by
  unfold decree
  decide
theorem remaining (w : List String) : decree «titus» w ∧ w ≠ brides ↔ w = greek := by
  have : greek ≠ brides := by decide
  unfold decree
  grind
theorem carrier : ¬ decree «titus» litter := by unfold decree; decide

end Talmud.BridalCrowns
