import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 101b:12. Rabbi Yohanan accounts for both Jeroboam’s merit and his punishment through the rebuke of Solomon.
MODEL: Separate credit for the rebuke from censure for its public character. Only these grounds are assessed. They do not determine every consequence of the reign.
-/
namespace Talmud.JeroboamPublicRebuke
open Catalog

def test (v w : Person) (r p m c : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«yerovam-(son-of-nebat)» ∧ ((m ↔ r) ∧ (c ↔ r ∧ p))

theorem criterion (r p m c : Prop) (q : test «rabbi-yochanan-b-napacha» «yerovam-(son-of-nebat)» r p m c) :
    (c → m) ∧ (m ∧ ¬c ↔ r ∧ ¬p) := by
  simp [test,«rabbi-yochanan-b-napacha»,«yerovam-(son-of-nebat)»] at * <;> grind

theorem boundary (r p m c : Prop) (q : test «rabbi-yochanan-b-napacha» «yerovam-(son-of-nebat)» r p m c) :
    (test «rabbi-yochanan-b-napacha» «yerovam-(son-of-nebat)» r (¬p) m c ↔ ¬r) ∧ test «rabbi-yochanan-b-napacha» «yerovam-(son-of-nebat)» r False m False := by
  simp [test,«rabbi-yochanan-b-napacha»,«yerovam-(son-of-nebat)»] at * <;> grind

end Talmud.JeroboamPublicRebuke
