import VerifiedTalmud.Catalog
/-! Sanhedrin 82b:9. SOURCE: Rav Sheshet contrasts a
designation with a given name and supplies two explanations for the former.
MODEL: distinguish which label is explained from how it is explained. -/
namespace Talmud.CozbiNames
open Catalog

def phrase : List String := ["לא", "כזבי", "שמה", "אלא", "שוילנאי", "בת", "צור", "שמה"]

inductive Reason | disobedience | wordplay deriving DecidableEq
def claims (a p : Person) (xs : List String) (primaryName called : List String) (r : Reason) :=
  a=«rav-sheshet» ∧ p=«cozbi» ∧ xs.take 4=["לא","כזבי","שמה","אלא"] ∧
  primaryName=(xs.drop 4).take 3 ∧ called=(xs.drop 1).take 1 ∧
  (r=.disobedience ∨ r=.wordplay)

theorem names (g c : List String) (r : Reason) :
    claims «rav-sheshet» «cozbi» phrase g c r ↔ g=["שוילנאי","בת","צור"] ∧ c=["כזבי"] := by
  cases r <;> simp [claims,phrase]

theorem independent (g c : List String) (r s : Reason) :
    claims «rav-sheshet» «cozbi» phrase g c r ↔ claims «rav-sheshet» «cozbi» phrase g c s := by
  rw [names,names]

theorem separate (g c : List String) (r : Reason) (h : claims «rav-sheshet» «cozbi» phrase g c r) :
    g.head? ≠ c.head? := by
  obtain ⟨rfl,rfl⟩ := (names _ _ _).mp h
  decide

theorem feasible :
    claims «rav-sheshet» «cozbi» phrase ["שוילנאי","בת","צור"] ["כזבי"] .disobedience ∧
    claims «rav-sheshet» «cozbi» phrase ["שוילנאי","בת","צור"] ["כזבי"] .wordplay := by
  simp [names]

end Talmud.CozbiNames
