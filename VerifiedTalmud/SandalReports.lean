import VerifiedTalmud.Catalog

namespace Talmud.SandalReports
open Catalog

/- SOURCE: Yevamot 102a:3–5.
MODELING: Rabba and Rav Yosef transmit two versions from Rav through Kahana. Use the initial permissions as inferred in the explanation. Compare counterfactual reversals only for the soft shoe, preserving the established sandal practice. -/

def allows (p : Person) (sandal reversed : Prop) :=
  sandal ∨ (p = «rabbah-b-nachmani» ∧ reversed) ∨ (p = «rav-yosef-b-chiyya» ∧ ¬reversed)

theorem agreement (s : Prop) :
    (allows «rabbah-b-nachmani» s False ↔ allows «rav-yosef-b-chiyya» s False)
      ↔ s := by
  have h : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  simp [allows,h]

theorem exchanged (s : Prop) :
    (allows «rabbah-b-nachmani» s True ↔ allows «rav-yosef-b-chiyya» s False) ∧
    (allows «rabbah-b-nachmani» s False ↔ allows «rav-yosef-b-chiyya» s True) := by
  have h : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  simp [allows,h,Ne.symm h]

theorem soft (r : Prop) :
    (allows «rabbah-b-nachmani» False r ↔ ¬allows «rav-yosef-b-chiyya» False r) := by
  have h : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  simp [allows,h,Ne.symm h]

end Talmud.SandalReports
