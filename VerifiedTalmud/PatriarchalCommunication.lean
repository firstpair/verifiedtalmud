import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 18b:17. Rabbi Yonatan reads the instruction to Moses as presupposing communication with the patriarchs.
MODEL: Yonatan represents the unqualified name here, without identification across passages. Assume a genuine instruction presupposes an available channel, not actual delivery or prior ignorance.
-/
namespace Talmud.PatriarchalCommunication
open Catalog

def test (v w : Person) (i c d : Prop) := v=«rabbi-yonatan» ∧ w=«moses» ∧ (i → c) ∧ (d → c)

theorem criterion (i c d : Prop) (h : test «rabbi-yonatan» «moses» i c d) :
    ¬c → ¬i ∧ ¬d := by
  simp [test,«rabbi-yonatan»,«moses»] at * <;> grind

theorem boundary (c d : Prop) :
    test «rabbi-yonatan» «moses» True c d ∧ ¬d ↔ c ∧ ¬d := by
  simp [test,«rabbi-yonatan»,«moses»] at * <;> grind

end Talmud.PatriarchalCommunication
