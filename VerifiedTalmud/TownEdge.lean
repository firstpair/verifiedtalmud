import VerifiedTalmud.Catalog

namespace Talmud.TownEdge
open Catalog
set_option autoImplicit false

/-! Three mutually exclusive zones in the argument. “Boundary”
means the outer area beyond the adjoining outskirts. -/
inductive Zone where | city | outskirts | boundary
def textFits (counts : Zone → Prop) (whereAt : Person → Zone) :=
  counts (whereAt «joshua»)
def closed (whereAt : Person → Zone) := whereAt «joshua» ≠ .city

theorem inference (counts : Zone → Prop) (whereAt : Person → Zone)
    (v : textFits counts whereAt) (h : closed whereAt) (b : ¬counts .boundary) :
    whereAt «joshua» = .outskirts ∧ counts .outskirts := by
  unfold closed at h
  unfold textFits at v
  cases e : whereAt «joshua» <;> simp [e] at h v ⊢ <;> first | assumption | contradiction

theorem possible (counts : Zone → Prop) :
    (∃ f, textFits counts f ∧ closed f) ↔ counts .outskirts ∨ counts .boundary := by
  constructor
  · rintro ⟨f,v,h⟩
    by_cases k : counts .boundary
    · exact Or.inr k
    · exact Or.inl (inference counts f v h k).2
  · rintro (o|b)
    · exact ⟨fun _ => .outskirts,o,by simp [closed]⟩
    · exact ⟨fun _ => .boundary,b,by simp [closed]⟩

theorem outer_reading :
    ∃ counts f, textFits counts f ∧ closed f ∧ ¬counts .outskirts ∧
      f «joshua» = .boundary :=
  ⟨fun z => z = .city ∨ z = .boundary,fun _ => .boundary,
    Or.inr rfl,by simp [closed],by simp,rfl⟩

theorem closure_required :
    ∃ counts f, textFits counts f ∧ ¬counts .boundary ∧ ¬counts .outskirts ∧
      f «joshua» = .city :=
  ⟨fun z => z = .city,fun _ => .city,rfl,by simp,by simp,rfl⟩

theorem unique (counts : Zone → Prop) (h : counts .city) (n : ¬counts .boundary)
    (k : ∃ f, textFits counts f ∧ closed f) (z : Zone) :
    counts z ↔ z ≠ .boundary := by
  have o := ((possible _).mp k).resolve_right n
  cases z <;> simp [h,n,o]

end Talmud.TownEdge
