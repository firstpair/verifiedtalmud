import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 4:3:5. The camel case under Resh Lakish mentions a double fine. Yose ben Abun locates it on the broker.
MODEL: Compare the surface seller reading and the broker reading under the same double assessment with distinct actors. No inference about ordinary custom is made.
-/
namespace Talmud.DoubleCamelFine
open Catalog

def test (v : Person) (brokerReading : Prop) (value seller broker : Nat) := v=«rabbi-shimon-b-lakish» ∧ (brokerReading ∧ seller=0 ∧ broker=2*value ∨ ¬brokerReading ∧ seller=2*value ∧ broker=0)

theorem criterion (v s b : Nat) (p : Prop) (_h : test «rabbi-shimon-b-lakish» p v s b) :
    s+b=2*v ∧ (s=0 ∨ b=0) := by
  simp [test] at * <;> grind

theorem boundary (v s b : Nat) (p : Prop) (_h : test «rabbi-shimon-b-lakish» p v s b) (_k : 0<v) :
    (s<b ↔ p) ∧ (b<s ↔ ¬p) := by
  simp [test] at * <;> grind

end Talmud.DoubleCamelFine
