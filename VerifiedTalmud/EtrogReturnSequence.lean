import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 2:3:4. Rabbi Yose son of Rabbi Abun explains return after acquisition and fulfillment by analogy to Rav Nahman bar Jacob’s gift of a citron.
MODEL: Model the return example with acquisition a, fulfillment f and return r in event order. Allow acquisition and fulfillment together. Require strict precedence over return. This does not settle other transfer conditions.
-/
namespace Talmud.EtrogReturnSequence
open Catalog

def test (v w : Person) (a f r : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ w=«rav-nachman-b-yaakov» ∧ (a≤f ∧ f<r)

theorem criterion (a f r : Nat) (q : test «rebbi-yose-b-rebbu-abun» «rav-nachman-b-yaakov» a f r) :
    a<r ∧ r-a=(f-a)+(r-f) := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (a f r k : Nat) (q : test «rebbi-yose-b-rebbu-abun» «rav-nachman-b-yaakov» a f r) :
    test «rebbi-yose-b-rebbu-abun» «rav-nachman-b-yaakov» a (f+k) r ↔ k<r-f := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.EtrogReturnSequence
