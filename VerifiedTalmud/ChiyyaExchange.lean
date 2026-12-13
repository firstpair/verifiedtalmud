import VerifiedTalmud.Catalog
/-! 85b:4–7. Interpret Ḥiyya’s reciprocal teaching as a round of sharing within each cohort. One pupil initially knows one part. An edge represents successful teaching from that part’s first pupil, without any relaying or assumptions about actual learning time. -/
namespace Talmud.ChiyyaExchange
open Catalog

def pupils : List String := ["ומקרינא", "חמשה", "ינוקי", "בחמשה", "חומשי", "ומתנינא", "שיתא", "ינוקי", "שיתא", "סדרי"]
def reciprocal : List String := ["אקרו", "אהדדי", "ואתנו", "אהדדי"]

def learns {n : Nat} (edges : Fin n → Fin n → Prop) (student unit : Fin n) :=
  student = unit ∨ edges unit student

def complete (source : Person) {n : Nat} (edges : Fin n → Fin n → Prop) :=
  source = «rabbi-chiyya» ∧ ∀ i j, learns edges i j

theorem exactEdges {n : Nat} (e : Fin n → Fin n → Prop) :
    complete «rabbi-chiyya» e ↔ ∀ i j, i ≠ j → e i j := by
  constructor
  · intro h i j d
    exact (h.2 j i).resolve_left (Ne.symm d)
  · intro h
    exact ⟨rfl, fun i j => by by_cases k : i = j; exact Or.inl k; exact Or.inr (h j i (Ne.symm k))⟩

theorem missingOne {n : Nat} (a b : Fin n) :
    complete «rabbi-chiyya» (fun i j => i ≠ a ∨ j ≠ b) ↔ a = b := by
  rw [exactEdges]
  constructor
  · intro h
    apply Classical.byContradiction
    intro d
    exact (h a b d).elim (fun k => k rfl) (fun k => k rfl)
  · rintro rfl i j d
    grind

theorem twoCohorts : complete «rabbi-chiyya» (fun i j : Fin 5 => i ≠ j) ∧
    complete «rabbi-chiyya» (fun i j : Fin 6 => i ≠ j) ∧ pupils.length = 10 ∧ reciprocal.length = 4 := by
  rw [exactEdges,exactEdges]
  exact ⟨fun _ _ h => h,fun _ _ h => h,rfl,rfl⟩

end Talmud.ChiyyaExchange
