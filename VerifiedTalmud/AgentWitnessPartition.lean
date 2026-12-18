import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 43a:16. The objection contrasts assigning one of three as agent with assigning all as agents.
MODEL: Assume at least one agent, two distinct witnesses and no dual role, counting only those sent. Let a and w count assigned roles and n the available people.
-/
namespace Talmud.AgentWitnessPartition
open Catalog

def test (n a w : Nat) := 1≤a ∧ 2≤w ∧ a+w≤n

def attribution16 : List String := ["מיתיבי", "אמר", "לשלשה", "צאו", "וקדשו", "לי", "האשה", "אחד", "שליח", "ושנים", "עדים", "דברי", "ב\"ש", "וב\"ה", "אומרים", "כולם", "שלוחין", "הן", "ואין", "שליח", "נעשה", "עד", "עד", "כאן", "לא", "פליגי", "אלא", "בשלשה", "אבל", "בשנים", "דברי", "הכל", "לא"]

def participant (p : Person) : Bool :=
  if p = «shammai» then decide ((attribution16.drop 12).take 1 = ["ב\"ש"]) else
  if p = «hillel» then decide ((attribution16.drop 13).take 1 = ["וב\"ה"]) else
  false

theorem criterion (n a w : Nat) (h : test n a w) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    (3≤n ∧ (n=3 → a=1 ∧ w=2)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem boundary (n a : Nat) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    ((test n a 2 ↔ 0<a ∧ 2≤n-a) ∧ ¬test n n 2) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.AgentWitnessPartition
