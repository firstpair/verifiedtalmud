import VerifiedTalmud.Catalog
/-! 29b:5. For the two effective bonds named in the baraita before Shabbat, plaster and potter’s clay each suffice to join the oil tube to the lamp. Holding the bond fixed preserves the result. A rule requiring a professional would disagree in the plaster case. -/
namespace Talmud.TheCraftsmansStandardForTheTube
open Catalog

def words : List String := ["ואם", "חברה", "היוצר", "מתחלה", "מותר", "וכו':", "תנא", "אם", "חברה", "בסיד", "ובחרסית", "מותר", "והאנן", "יוצר", "תנן", "מאי", "יוצר", "כעין", "יוצר:"]

abbrev attached837 (_artisan plaster clay : Bool) := plaster || clay

theorem textualCase (clay plaster : Bool) :
    ((words.drop 7).take 5 = ["אם", "חברה", "בסיד", "ובחרסית", "מותר"]) ∧
    (attached837 false true clay = true ∧ attached837 false plaster true = true) := by
  refine ⟨by decide, ?_⟩
  cases clay <;> cases plaster <;> decide

theorem consequence (plaster clay : Bool) :
    ((words.drop 15).take 4 = ["מאי", "יוצר", "כעין", "יוצר:"]) ∧
    (attached837 true plaster clay = attached837 false plaster clay ∧ attached837 false true false ≠ (false && true)) := by
  refine ⟨by decide, ?_⟩
  cases plaster <;> cases clay <;> decide

end Talmud.TheCraftsmansStandardForTheTube
