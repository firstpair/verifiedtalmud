import VerifiedTalmud.Catalog
/-! Taanit 24b:11–13. SOURCE: Hanina's two contrasting
descriptions before each change in rain. MODEL: use exactly the two
reported states. Comfort refers only to the person or group named in
each statement. Do not generalize to all travelers or actual weather. -/
namespace Talmud.TravelersRain
open Catalog

def report (p : Person) (away rain self world : Bool) :=
  p=«rabbi-chanina-b-dosa» ∧ ((away=true ∧ rain=true ∧ self=false ∧ world=true) ∨
           (away=false ∧ rain=false ∧ self=true ∧ world=false))

theorem character (a r s w : Bool) :
    report «rabbi-chanina-b-dosa» a r s w ↔ r=a ∧ s=(!r) ∧ w=r := by
  cases a <;> cases r <;> cases s <;> cases w <;> simp [report]

theorem conflict (a r s w : Bool) (h : report «rabbi-chanina-b-dosa» a r s w) : s≠w := by
  obtain ⟨rfl,rfl,rfl⟩ := (character _ _ _ _).mp h
  cases w <;> decide

theorem change (a r s w b t u v : Bool)
    (h : report «rabbi-chanina-b-dosa» a r s w) (i : report «rabbi-chanina-b-dosa» b t u v) (d : a≠b) :
    r≠t ∧ s≠u ∧ w≠v := by
  obtain ⟨rfl,rfl,rfl⟩ := (character _ _ _ _).mp h
  obtain ⟨rfl,rfl,rfl⟩ := (character _ _ _ _).mp i
  cases w <;> cases v <;> simp_all

theorem reverse (a r s w : Bool) :
    report «rabbi-chanina-b-dosa» a r s w ↔ report «rabbi-chanina-b-dosa» (!a) (!r) w s := by
  rw [character,character]
  cases a <;> cases r <;> cases s <;> cases w <;> decide

end Talmud.TravelersRain
