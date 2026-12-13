import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 3:6:3. Samuel assigns both sanctifications to future acts. Bar Kappara assigns one to a past and one to a future act.
MODEL: Aggregate pairs of sanctifications, counting temporal references rather than distinct garments. Exclude exceptional single endpoints.
-/
namespace Talmud.SanctificationPerspectives
open Catalog

def test (v : Person) (pairs future past : Nat) := v=«shmuel-(amora)» ∧ future=2*pairs ∧ past=0 ∨ v=«bar-kappara» ∧ future=pairs ∧ past=pairs

theorem criterion (p f q a b : Nat) (_h : test «shmuel-(amora)» p f q) (_k : test «bar-kappara» p a b) :
    f+q=a+b ∧ f-a=b := by
  simp [test,«shmuel-(amora)»,«bar-kappara»] at * <;> grind

theorem boundary (p f q : Nat) :
    test «shmuel-(amora)» p f q ∧ test «bar-kappara» p f q ↔ p=0 ∧ f=0 ∧ q=0 := by
  simp [test,«shmuel-(amora)»,«bar-kappara»] at * <;> grind

end Talmud.SanctificationPerspectives
