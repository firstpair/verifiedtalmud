import VerifiedTalmud.Catalog

/-! Jerusalem Sotah 9:13:2–3 and Sotah 48b:2,6.
Keep the three proposed pairs apart. Two distinct reports in Rav's
name must not be collapsed into one value indexed only by speaker.
Rav Huna's proposal is compared as a proposal, even though challenged. -/
namespace Talmud.EarlierProphets
open Catalog

inductive Report where
  | jonathan | abba | jeremiahTradition
  deriving DecidableEq

def authority : Report → Person
  | .jonathan => «rabbi-yonatan»
  | .abba | .jeremiahTradition => rav

def pair : Report → List Person
  | .jonathan => [«samuel-(prophet)»,«king-david»]
  | .abba => [«gad-the-seer»,natan]
  | .jeremiahTradition => [jeremiah,«barukh-ben-neriah»]

def late := [haggai,zechariah,malachi]

theorem in_ravs_name (p : Person) :
    (∃ r, authority r = rav ∧ p ∈ pair r) ↔
    p = «gad-the-seer» ∨ p = natan ∨ p = jeremiah ∨ p = «barukh-ben-neriah» := by
  constructor
  · rintro ⟨r,h,k⟩
    cases r
    · exact False.elim ((by decide : «rabbi-yonatan» ≠ rav) h)
    · exact (show p = «gad-the-seer» ∨ p = natan by simpa [pair] using k).imp_right Or.inl
    · exact .inr (.inr (by simpa [pair] using k))
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨.abba,rfl,by decide⟩
    · exact ⟨.abba,rfl,by decide⟩
    · exact ⟨.jeremiahTradition,rfl,by decide⟩
    · exact ⟨.jeremiahTradition,rfl,by decide⟩

theorem no_single_record : ¬∃ named : Person → Person → Prop,
    ∀ r p, named (authority r) p ↔ p ∈ pair r := by
  rintro ⟨named,h⟩
  have v : named rav natan := (h .abba _).mpr (by decide)
  exact (by decide : natan ∉ pair .jeremiahTradition) ((h .jeremiahTradition _).mp v)

theorem identifies_report (r s : Report) (p : Person)
    (hr : p ∈ pair r) (hs : p ∈ pair s) : r = s := by
  have distinct : ∀ a b : Report, a ≠ b → ∀ x ∈ pair a, x ∉ pair b := by
    intro a b d x hx
    cases a <;> cases b <;> first | exact False.elim (d rfl) |
      (simp [pair] at hx; rcases hx with rfl|rfl <;> decide)
  exact Classical.byContradiction fun h => distinct r s h p hr hs

def proposal (p : Person) :=
  p = «king-david» ∨ p = «samuel-(prophet)» ∨ p = «king-solomon»

theorem overlap (p : Person) :
    (proposal p ∧ ∃ r, p ∈ pair r) ↔ p = «king-david» ∨ p = «samuel-(prophet)» := by
  constructor
  · rintro ⟨h,r,k⟩
    rcases h with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
    · have no : «king-solomon» ∉ pair r := by cases r <;> decide
      exact False.elim (no k)
  · rintro (rfl|rfl) <;> exact ⟨by unfold proposal; decide,.jonathan,by decide⟩

theorem addition (p : Person) :
    (proposal p ∧ p ∉ pair .jonathan) ↔ p = «king-solomon» := by
  constructor
  · rintro ⟨h,k⟩
    rcases h with rfl|rfl|e
    · exact False.elim (k (by decide))
    · exact False.elim (k (by decide))
    · exact e
  · rintro rfl
    exact ⟨.inr (.inr rfl), by decide⟩

theorem excludes_last (r : Report) (p : Person) (h : p ∈ pair r) :
    p ≠ haggai ∧ p ≠ zechariah ∧ p ≠ malachi := by
  cases r <;> simp [pair] at h <;> rcases h with rfl|rfl <;> decide

theorem exclusion_insufficient : ∃ a b : Report,
    authority a = rav ∧ authority b = rav ∧ pair a ≠ pair b ∧
    ∀ p ∈ late, p ∉ pair a ∧ p ∉ pair b := by
  refine ⟨.abba,.jeremiahTradition,rfl,rfl,by decide,?_⟩
  intro p h
  simp [late] at h
  rcases h with rfl|rfl|rfl <;> decide

/-- Rav Naḥman's two consultations, with an unrestricted answer
relation for all other priests and reigns. -/
theorem reign_insufficient (answers : Person → Person → Prop)
    (yes : answers «king-david» «zadok-the-priest»)
    (no : ¬answers «king-david» abiathar) :
    ¬∃ byReign : Person → Prop, ∀ king priest, answers king priest ↔ byReign king := by
  rintro ⟨f,h⟩
  exact no ((h _ _).mpr ((h _ _).mp yes))

end Talmud.EarlierProphets
