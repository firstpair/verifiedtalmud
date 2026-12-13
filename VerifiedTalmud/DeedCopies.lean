import VerifiedTalmud.Catalog
/-! 171a:2–4. ANSWERS Distinguish gifts from sales with and without recourse in the two proposed readings of Rav. -/
namespace Talmud.DeedCopies
open Catalog

inductive Paper where | gift | recourse | noRecourse deriving DecidableEq
def fits (reader source : Person) (d : Paper) := source = «rav» ∧
    (d = .gift ∨ (reader = «rabbah-b-nachmani» ∧ d = .noRecourse))

theorem enlargement (d : Paper) :
    (fits «rabbah-b-nachmani» «rav» d ∧ ¬fits «rav-yosef-b-chiyya» «rav» d) ↔ d = .noRecourse := by
  cases d <;> unfold fits <;> decide

theorem common (d : Paper) :
    (fits «rabbah-b-nachmani» «rav» d ↔ fits «rav-yosef-b-chiyya» «rav» d) ↔ d = .gift ∨ d = .recourse := by
  cases d <;> unfold fits <;> decide

end Talmud.DeedCopies
