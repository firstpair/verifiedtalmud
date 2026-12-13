import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 55b:9-11. Rabbi Shimon ben Elazar’s extension to other creatures could attach to either clause until the shorter report isolates the strict one.
MODEL: Classify human and other-creature causes separately, with neither representing the heavenly case. The flag selects strict attachment.
-/
namespace Talmud.ShriveledLungAttachment
open Catalog

def test (v : Person) (h o s : Prop) := v=«rabbi-shimon-b-elazar» ∧ (h ∨ (o ∧ s))

theorem criterion (h o : Prop) :
    test «rabbi-shimon-b-elazar» h o True ∧ ¬test «rabbi-shimon-b-elazar» h o False ↔ ¬h ∧ o := by
  simp [test] at * <;> grind

theorem boundary (h o s : Prop) (q : test «rabbi-shimon-b-elazar» h o s) (k : ¬h) :
    s ∧ o ∧ ¬test «rabbi-shimon-b-elazar» h False s := by
  simp [test] at * <;> grind

end Talmud.ShriveledLungAttachment
