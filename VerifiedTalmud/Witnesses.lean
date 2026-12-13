import VerifiedTalmud.Catalog

/-!
# Makkot 24b:2–4
Under Rabbi Akiva's reading of Isaiah 8:2 the two prophecies are linked.
The model concerns the inferences licensed by a reading, not the historical
truth of the events. Uriah is the attribution in this passage, even though
the words of the first prophecy are cited from Micah 3:12.
-/
namespace Talmud.Witnesses
open Catalog

abbrev World := Person → Bool
abbrev Possible := World → Prop

def assures (cases : Possible) (p : Person) :=
  ∀ w, cases w → w p = true

def after (cases : Possible) (p : Person) : Possible :=
  fun w => cases w ∧ w p = true

def linked (cases : Possible) (earlier later : Person) :=
  ∀ w, cases w → w earlier = true → w later = true

/-- The weakest restriction on possible histories that licenses the inference. -/
theorem necessary_and_sufficient (cases : Possible) (a b : Person) :
    assures (after cases a) b ↔ linked cases a b := by
  constructor
  · exact fun h w hw ha => h w ⟨hw,ha⟩
  · exact fun h w hw => h w hw.1 hw.2

def reading (teacher : Person) : Possible := fun w =>
  teacher = Person.akiva ∧ (w uriah = true → w zechariah = true)

theorem earlier_uncertainty :
    (∃ w, reading Person.akiva w ∧ w zechariah = false) ∧
    (∃ w, reading Person.akiva w ∧ w zechariah = true) := by
  exact ⟨⟨fun _ => false,⟨rfl,by simp⟩,rfl⟩,⟨fun _ => true,⟨rfl,by simp⟩,rfl⟩⟩

theorem later_assurance :
    assures (after (reading Person.akiva) uriah) zechariah ∧
      ∃ w, after (reading Person.akiva) uriah w := by
  exact ⟨fun _ h => h.1.2 h.2,fun _ => true,⟨rfl,by simp⟩,rfl⟩

theorem assurance_without_converse :
    ¬ assures (after (reading Person.akiva) zechariah) uriah := by
  intro h
  let w : World := fun p => decide (p = zechariah)
  have h₁ : w uriah = false := by decide +revert
  have h₂ : w zechariah = true := by decide +revert
  have impossible := h w ⟨⟨rfl,by simp [h₂]⟩,h₂⟩
  simp [h₁] at impossible

theorem unlinked :
    ¬ assures (after (fun _ => True) uriah) zechariah := by
  intro h
  have k := h (fun p => decide (p = uriah)) ⟨trivial,by decide⟩
  revert k
  decide

theorem observation_changes_assurance (cases : Possible) :
    (¬ assures cases zechariah ∧ assures (after cases uriah) zechariah) ↔
    (linked cases uriah zechariah ∧
      ∃ w, cases w ∧ w uriah = false ∧ w zechariah = false) := by
  rw [necessary_and_sufficient]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨h,?_⟩
    apply Classical.byContradiction
    intro none
    apply n
    intro w hw
    cases a : w uriah
    · cases b : w zechariah
      · exact False.elim (none ⟨w,hw,a,b⟩)
      · rfl
    · exact h _ hw a
  · rintro ⟨h,w,hw,_,hz⟩
    exact ⟨fun k => Bool.false_ne_true (hz.symm.trans (k w hw)),h⟩

/- The original wording must not be silently reassigned in the formal
   inference. Indexing the phrase under Micah alone is insufficient. -/
theorem distinct_attributions :
    ¬ assures (after (reading Person.akiva) micah) zechariah := by
  intro h
  let w : World := fun p => decide (p = micah)
  have hu : w uriah = false := by decide +revert
  have hz : w zechariah = false := by decide +revert
  have hm : w micah = true := by decide +revert
  have k := h w ⟨⟨rfl,by simp [hu]⟩,hm⟩
  simp [hz] at k
end Talmud.Witnesses
