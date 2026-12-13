import VerifiedTalmud.Catalog

namespace Talmud.ColorStandards
open Catalog

/- SOURCE: Jerusalem Niddah 2:6:1–2. This formalizes the text's
ritual classifications and comparisons only. Its color names are
discrete labels, not empirical or diagnostic measurements. -/
inductive Base where | red | saffron | earth | wine
  deriving DecidableEq
open Base

/-- Compare the two accounts of the source of the black label.
A source denotes a possible origin under the reported account. -/
def origin (p : Person) (c : Base) :=
  p = «shmuel-(amora)» ∨ ((p = rav ∨ p = «rabbi-yochanan-b-napacha») ∧ c = red)

theorem possible_origins (c : Base) :
    (origin rav c ↔ origin «rabbi-yochanan-b-napacha» c) ∧
    ((origin «shmuel-(amora)» c ∧ ¬ origin rav c) ↔ c ≠ red) := by
  cases c <;> unfold origin <;> decide

theorem no_unique_source :
    (∀ x y, origin rav x → origin rav y → x = y) ∧
    ¬ (∀ x y, origin «shmuel-(amora)» x → origin «shmuel-(amora)» y → x = y) := by
  constructor
  · intro x y hx hy
    have n : rav ≠ «shmuel-(amora)» := by decide
    simp [origin,n] at hx hy
    exact hx.trans hy.symm
  · exact fun f => Base.noConfusion (f red wine (Or.inl rfl) (Or.inl rfl))

/- 2:6:2. Separate Hama bar Yosef's inference of a genuine
distinction from the stronger claim of a specific number of
categories. -/
def distinction {C : Type} (reporter teacher : Person) (p : C → Prop) :=
  reporter = «rebbi-hama-b-joseph» ∧ teacher = «rabbi-oshaya» ∧
  (∃ c, p c) ∧ ∃ c, ¬ p c

theorem two_required {C : Type} (p : C → Prop)
    (h : distinction «rebbi-hama-b-joseph» «rabbi-oshaya» p) :
    ∃ x y, x ≠ y ∧ p x ∧ ¬ p y := by
  obtain ⟨x,hx⟩ := h.2.2.1
  obtain ⟨y,hy⟩ := h.2.2.2
  exact ⟨x,y,fun e => hy (e ▸ hx),hx,hy⟩

theorem number_undetermined :
    ∃ p : Bool → Prop, distinction «rebbi-hama-b-joseph» «rabbi-oshaya» p ∧
      ∀ x y, p x → p y → x = y := by
  exact ⟨fun b => b = true,⟨rfl,rfl,⟨true,rfl⟩,⟨false,by decide⟩⟩,
    fun _ _ x y => x.trans y.symm⟩

/- 2:7:1,3. Hold the reference color fixed. The black case here
is the depth comparison only, before the gloss distinction. -/
inductive Depth where | lighter | matchRef | darker
  deriving DecidableEq
open Depth

def classified (speaker : Person) (black : Bool) (d : Depth) :=
  d = matchRef ∨ (d = darker ∧ (speaker = «rabbi-shimon-b-lakish» ∨
    (speaker = «rabbi-yochanan-b-napacha» ∧ black = true)))

theorem depth_gap (black : Bool) (d : Depth) :
    (classified «rabbi-shimon-b-lakish» black d ∧
     ¬ classified «rabbi-yochanan-b-napacha» black d) ↔
      black = false ∧ d = darker := by
  cases d <;> cases black <;> unfold classified <;> decide

def follows (p : Person) (town : Bool) (teacher : Person) :=
  p = «rav-yehudah-b-yechezkel» ∧
    teacher = if town then «rabbi-shimon-b-lakish» else «rabbi-yochanan-b-napacha»

theorem local_practice (a b : Person) (black : Bool) (d : Depth)
    (town : follows «rav-yehudah-b-yechezkel» true a)
    (personal : follows «rav-yehudah-b-yechezkel» false b) :
    (¬ (classified a black d ↔ classified b black d)) ↔ black = false ∧ d = darker := by
  rw [town.2,personal.2]
  cases d <;> cases black <;> unfold classified <;> decide

theorem comparison_insufficient :
    (∀ d, d ≠ darker → (classified «rabbi-shimon-b-lakish» false d ↔
       classified «rabbi-yochanan-b-napacha» false d)) ∧
    ¬ (∀ d, classified «rabbi-shimon-b-lakish» false d ↔
       classified «rabbi-yochanan-b-napacha» false d) := by
  constructor
  · intro d h
    cases d <;> simp_all [classified]
  · exact fun f => (depth_gap false darker |>.mpr ⟨rfl,rfl⟩).2
      ((f darker).mp (Or.inr ⟨rfl,Or.inl rfl⟩))

/- 2:7:6. Reconstruct a possible threshold for consultation from
the closing explicit contrast of three practical precedents with
two. This does not resolve the earlier variant or assert a rule. -/
def threshold (teacher firstColleague secondColleague : Person) (n : Nat) :=
  teacher = rabi ∧ firstColleague = «rabbi-yochanan-b-napacha» ∧
  secondColleague = «rabbi-shimon-b-lakish» ∧ n ≤ 3 ∧ ¬ n ≤ 2

theorem precedent (n : Nat) :
    threshold rabi «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» n ↔ n = 3 := by
  simp [threshold]
  omega

/- 2:7:8. Pure is represented by false, impure by true.
Compare explanation by illumination alone with a change over time. -/
def sequence (speaker : Person) (firstNight day secondNight : Bool) :=
  speaker = rabi ∧ firstNight = true ∧ day = false ∧ secondNight = false

theorem light_insufficient (f : Bool → Bool) :
    ¬ sequence rabi (f false) (f true) (f false) := by
  simp [sequence]
  grind

theorem fading_possible :
    ∃ f : Nat → Bool, sequence rabi (f 0) (f 1) (f 2) ∧
      ∀ i j, i ≤ j → f j = true → f i = true := by
  refine ⟨fun i => decide (i = 0),by simp [sequence],?_⟩
  simp
  omega

end Talmud.ColorStandards
