import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 38a:1. The Gemara identifies Zerubbabel with Nehemiah son of Hacaliah in this exposition.
MODEL: Test this identification as a local coreference hypothesis using records assigned to two distinct catalog names. It is not asserted as historical identity.
-/
namespace Talmud.ExilicIdentityReading
open Catalog

def test (v : Person) (other : Person) (recordId : Person → Nat) := v=«zerubavel» ∧ other=«nehemiah» ∧ recordId v=recordId other

theorem criterion (f : Person → Nat) (h : test «zerubavel» «nehemiah» f) (P : Nat → Prop) :
    P (f «zerubavel») ↔ P (f «nehemiah») := by
  rw [h.2.2]

theorem boundary (f : Person → Nat) (h : test «zerubavel» «nehemiah» f) :
    ¬Function.Injective f := by
  intro k
  have x := k h.2.2
  simp [«zerubavel»,«nehemiah»] at x

end Talmud.ExilicIdentityReading
