import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 8:3:5. Rabbi Abun bar Hiyya is cited both generally and in a Caesarean report specifying blindness in one eye.
MODEL: Compare the explanation from appearing with a single painted eye with the narrower reported example requiring blindness in the other. These are possible illustrations, not conditions on liability or a claim about ordinary behavior.
-/
namespace Talmud.KohlSingleEyeCases
open Catalog

def test (v : Person) (b s p x : Prop) := v=«rebbi-abun-b-rebbi-hiyya» ∧ (s ∧ p ∧ (x → b))

theorem criterion (b s p : Prop) :
    test «rebbi-abun-b-rebbi-hiyya» b s p False ∧ ¬test «rebbi-abun-b-rebbi-hiyya» b s p True ↔ s ∧ p ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (b s p : Prop) (h : test «rebbi-abun-b-rebbi-hiyya» b s p True) :
    test «rebbi-abun-b-rebbi-hiyya» (¬b) s p False ∧ ¬test «rebbi-abun-b-rebbi-hiyya» (¬b) s p True ∧ b := by
  simp [test] at * <;> grind

end Talmud.KohlSingleEyeCases
