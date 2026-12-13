import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 42b:8-9. Rabbi Yehuda’s measured temed obligation is reconciled with an exemption for doubtful produce.
MODEL: Use the first answer only. Equal return e forces underlying liability l while further tithing d of doubtful produce requires liability and suspicion s.
-/
namespace Talmud.TemedSuspicionProof
open Catalog

def test (v : Person) (e l s d : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((e → l) ∧ (d ↔ l ∧ s))

theorem criterion (l s : Prop) :
    test «rabbi-yehudah-b-ilai» True l s False ↔ l ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (e l : Prop) :
    (test «rabbi-yehudah-b-ilai» e l True True ∧ test «rabbi-yehudah-b-ilai» e l False False) ↔ l := by
  simp [test] at * <;> grind

end Talmud.TemedSuspicionProof
