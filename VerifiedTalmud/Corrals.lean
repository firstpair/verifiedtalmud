import VerifiedTalmud.Catalog

/-! Jerusalem Sheviit 3:3:1–5,7. Compare simultaneous and sequential
use of four separate sites. Each site is modeled as one full enclosure,
of area two beit seah. No inference about a permissible field shape. -/
namespace Talmud.Corrals
open Catalog

abbrev Site := Fin 4
def visited (path : List Site) := (List.finRange 4).filter (· ∈ path)
def area (path : List Site) := 2 * (visited path).length
def four (speaker : Person) (path : List Site) :=
  speaker = «rabbi-shimon-b-elazar» ∧ ∀ site, site ∈ path

private theorem unique_sites (path : List Site) : (visited path).Nodup :=
  (List.nodup_finRange 4).filter _

private theorem in_sites {site : Site} {path : List Site} : site ∈ visited path ↔ site ∈ path := by
  simp [visited]

theorem ceiling (path : List Site) : area path ≤ 8 := by
  have h := (unique_sites path).length_le_of_subset (l₂ := List.finRange 4)
    (fun {w} _ => List.mem_finRange w)
  rw [List.length_finRange] at h
  unfold area
  omega

theorem full_area (path : List Site) :
    four «rabbi-shimon-b-elazar» path ↔ area path = 8 := by
  have hi := ceiling path
  unfold area at *
  constructor
  · intro f
    have h := (List.nodup_finRange 4).length_le_of_subset (l₂ := visited path)
      (fun {w} _ => in_sites.mpr (f.2 w))
    rw [List.length_finRange] at h
    omega
  · intro h
    refine ⟨rfl,fun site => ?_⟩
    apply Classical.byContradiction
    intro no
    have unique : (site :: visited path).Nodup :=
      List.nodup_cons.mpr ⟨fun k => no (in_sites.mp k), unique_sites path⟩
    have bound := unique.length_le_of_subset (l₂ := List.finRange 4)
      (fun {w} _ => List.mem_finRange w)
    rw [List.length_cons,List.length_finRange] at bound
    omega

theorem minimum_sites (path : List Site) (h : four «rabbi-shimon-b-elazar» path) :
    4 ≤ path.length := by
  have bound := (List.nodup_finRange 4).length_le_of_subset (l₂ := path)
    (fun {w} _ => h.2 w)
  simpa using bound

theorem successive (path : List Site) (h : four «rabbi-shimon-b-elazar» path)
    (turns : Nat) (initial : path.length = turns + 1) :
    3 ≤ turns := by
  have := minimum_sites _ h
  omega

theorem count_insufficient :
    ∃ a b : List Site, a.length = b.length ∧ four «rabbi-shimon-b-elazar» a ∧
      area b = 4 ∧ ¬four «rabbi-shimon-b-elazar» b := by
  refine ⟨[0,1,2,3],[0,1,0,1],rfl,(full_area _).mpr (by decide),by decide,?_⟩
  rw [full_area]
  decide

/-- The exception when the entire field has only four units.
Measure a unit in any positive number of smaller parts. -/
def reserve (parts used : Nat) := ∃ left, 0 < left ∧ used + left = 4 * parts

theorem leave_some (parts used : Nat) : reserve parts used ↔ used < 4 * parts := by
  constructor
  · rintro ⟨n,h,k⟩
    omega
  · intro h
    exact ⟨4*parts-used,by omega⟩

theorem two_complete (parts : Nat) :
    ¬ reserve parts (2 * parts + 2 * parts) := by
  rw [leave_some]
  omega

/-- "Long" remains a separate hypothesis, with no invented cutoff. -/
def move (long : Prop) (days day : Nat) := long ∧ 1 ≤ day ∧ day < days

theorem final_day (long : Prop) (days : Nat) :
    (∃ day, move long days day) ↔ long ∧ 2 ≤ days := by
  constructor
  · rintro ⟨_,p,h,k⟩
    exact ⟨p,by omega⟩
  · rintro ⟨p,h⟩
    exact ⟨1,p,by omega⟩

end Talmud.Corrals
