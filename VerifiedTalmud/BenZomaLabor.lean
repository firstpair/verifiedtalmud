import VerifiedTalmud.Catalog
/-! 58a:3–4. Count the named operations in the two lists with exact Hebrew words. Read the contrast as direct personal work versus benefiting from the work of others. Do not assign a duration to any task. -/
namespace Talmud.BenZomaLabor
open Catalog

def bread : List String := ["חרש", "וזרע", "וקצר", "ועמר", "ודש", "וזרה", "וברר", "וטחן", "והרקיד", "ולש", "ואפה"]
def clothing : List String := ["גזז", "ולבן", "ונפץ", "וטוה", "וארג"]

def own (observer : Person) (steps : List String) := if observer = «adam» then steps.length else 0

theorem counts : own «adam» bread = 11 ∧ own «adam» clothing = 5 ∧
    own «adam» bread - own «adam» clothing = 6 := by
  unfold own bread clothing
  decide

theorem unseen (x : List String) :
    own «adam» x = own «shimon-b-zoma» x ↔ x = [] := by
  simp [own,show «shimon-b-zoma» ≠ «adam» by decide]

theorem together : own «adam» (bread ++ clothing) = 16 ∧
    own «shimon-b-zoma» (bread ++ clothing) = 0 ∧ (bread ++ clothing).Nodup := by
  unfold own bread clothing
  decide

end Talmud.BenZomaLabor
