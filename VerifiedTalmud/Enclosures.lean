import VerifiedTalmud.Catalog

/-!
# Gaps, hanging walls and symbolic fences in Jerusalem Eruvin and Sukkah

MODELING: These are isolated tests for individual features. Suitability
of an entire enclosure requires further conditions. In the first two
sections u > 0 counts equal ticks per handbreadth. The final comparison
uses cubits instead. No practical ruling is inferred, in particular in
view of Rabbi Abbahu's caution in Jerusalem Sukkah 1:1:14.
-/

namespace Talmud.Enclosures
open Catalog

/-! ## Three ropes. Jerusalem Eruvin 1:9:1–2

SOURCE: The English Mishnah says "more than ten". The Hebrew calls
for a total of ten. Rabbi Zeira explicitly includes ten in 1:9:2.
We model his lower bound. Count the gap from ground to the first rope
and the two gaps between ropes. t is combined vertical rope thickness.
-/

def reaches (speaker : Person) (u height : Nat) : Prop :=
  speaker = «rav-zera» ∧ 10*u ≤ height

def ropes (speaker : Person) (u t x y z : Nat) : Prop :=
  x < 3*u ∧ y < 3*u ∧ z < 3*u ∧ reaches speaker u (t + x + y + z)

theorem thickness_bound (u t x y z : Nat) (h : ropes «rav-zera» u t x y z) :
    u + 3 ≤ t := by
  unfold ropes reaches at h
  omega

theorem feasible (u t : Nat) (pos : 0 < u) :
    (∃ x y z, ropes «rav-zera» u t x y z) ↔ u + 3 ≤ t := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact thickness_bound u t x y z h
  · intro h
    refine ⟨3*u - 1, 3*u - 1, 3*u - 1, ?_⟩
    simp [ropes, reaches]
    omega

theorem tight_spacing (u x y z : Nat) (pos : 0 < u) :
    ropes «rav-zera» u (u+3) x y z ↔
      x = 3*u - 1 ∧ y = 3*u - 1 ∧ z = 3*u - 1 := by
  simp [ropes, reaches]
  omega

theorem exact_ten (u : Nat) (pos : 0 < u) :
    ∃ t x y z, ropes «rav-zera» u t x y z ∧ t + x + y + z = 10*u := by
  refine ⟨u + 3, 3*u - 1, 3*u - 1, 3*u - 1, ?_, ?_⟩
  · exact (tight_spacing u _ _ _ pos).2 ⟨rfl,rfl,rfl⟩
  · omega

theorem one_open_gap (u t x y z : Nat) (gap : 3*u ≤ y) :
    ¬ ropes «rav-zera» u t x y z := by
  intro h
  exact (Nat.not_lt.mpr gap) h.2.1

/-- Test only the measured height. The passage raises a question about
a raised wall and about treating small gaps as closed. -/
theorem raised_seven (u gap : Nat) (g : gap < 3*u) :
    ¬ reaches «rav-zera» u (7*u + gap) := by
  simp [reaches]
  omega

theorem compensating_excess (u gap extra : Nat) (g : gap < 3*u) :
    0 < 3*u - gap ∧ (reaches «rav-zera» u (7*u + extra + gap) ↔ 3*u - gap ≤ extra) := by
  simp [reaches]
  omega

/-! ## Hanging walls. Jerusalem Sukkah 1:10:1–2

Restrict the comparison to panels at least ten handbreadths long,
suspended from the top. The anonymous rule requires the bottom to lie
less than three handbreadths above ground. The two reports differ on
extending Rabbi Yose's allowance to Shabbat. Hanina's identification
with the son of Hama is provisional.
-/

def suspended (teacher : Person) (u panel : Nat) : Prop :=
  teacher = «rabbi-yose-b-chalafta» ∧ 10*u ≤ panel

def grounded (u panel gap : Nat) : Prop := 10*u ≤ panel ∧ gap < 3*u

theorem hanging_gap (u panel gap : Nat) :
    (suspended «rabbi-yose-b-chalafta» u panel ∧ ¬ grounded u panel gap) ↔
    10*u ≤ panel ∧ 3*u ≤ gap := by
  simp [suspended, grounded]
  omega

/-- The second report is an inference from the story of the quilts at
Sepphoris. The source does not state their actual measurements. -/
def onSabbath (reporter teacher : Person) (u panel gap : Nat) : Prop :=
  teacher = «rabbi-yose-b-chalafta» ∧
  ((reporter = «rabbi-yochanan-b-napacha» ∧ grounded u panel gap) ∨
   (reporter = «rabbi-chanina-b-chama» ∧ suspended teacher u panel))

theorem reports_differ (u panel gap : Nat) :
    (onSabbath «rabbi-chanina-b-chama» «rabbi-yose-b-chalafta» u panel gap ∧
     ¬ onSabbath «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» u panel gap) ↔
      10*u ≤ panel ∧ 3*u ≤ gap := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-chanina-b-chama» := by decide
  simp [onSabbath, ne, Ne.symm ne, grounded, suspended]
  omega

theorem threshold_example (u : Nat) (pos : 0 < u) :
    onSabbath «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» u (10*u) (3*u-1) ∧
    ¬ onSabbath «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» u (10*u) (3*u) ∧
    onSabbath «rabbi-chanina-b-chama» «rabbi-yose-b-chalafta» u (10*u) (3*u) := by
  obtain ⟨yes,no⟩ := (reports_differ u (10*u) (3*u)).2 ⟨by omega,by omega⟩
  exact ⟨⟨rfl,.inl ⟨rfl, by unfold grounded; omega⟩⟩, no, yes⟩

theorem extend_panel (u panel gap drop : Nat)
    (clear : gap < 3*u) (enough : 10*u ≤ panel) (_hd : drop ≤ gap) :
    onSabbath «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» u (panel+drop) (gap-drop) ∧
    onSabbath «rabbi-chanina-b-chama» «rabbi-yose-b-chalafta» u (panel+drop) (gap-drop) := by
  exact ⟨⟨rfl,.inl ⟨rfl, by omega, by omega⟩⟩, ⟨rfl,.inr ⟨rfl, rfl, by omega⟩⟩⟩

/-! ## Symbolic fences. Compare Eruvin 1:9:5 and Sukkah 1:1:13

We test only heights in the reported range up to one hundred cubits.
The beam limit is a parameter. Rabbi Yudan applies it to Shabbat.
The alternative in Sukkah is given under Rabbi Yose's name. Eruvin
adds a reference to Rabbi, so we do not resolve the chain from that
parallel. Require all four sides before comparing the two height tests.
-/

def inRange (speaker : Person) (height : Nat) : Prop :=
  speaker = «rabbi-shimon-b-lakish» ∧ height ≤ 100

def fence (speaker : Person) (beam height sides : Nat) : Prop :=
  sides = 4 ∧ ((speaker = «rabbi-yudan» ∧ height ≤ beam) ∨
               speaker = «rabbi-yose-b-chalafta»)

theorem fence_gap (beam height sides : Nat) (h : inRange «rabbi-shimon-b-lakish» height) :
    (fence «rabbi-yose-b-chalafta» beam height sides ∧
     ¬ fence «rabbi-yudan» beam height sides) ↔
    sides = 4 ∧ beam < height ∧ height ≤ 100 := by
  have ne : «rabbi-yudan» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [fence, ne, Ne.symm ne]
  have := h.2
  omega

theorem first_height (beam : Nat) :
    (∃ h, inRange «rabbi-shimon-b-lakish» h ∧
      fence «rabbi-yose-b-chalafta» beam h 4 ∧ ¬ fence «rabbi-yudan» beam h 4) ↔
    beam < 100 := by
  constructor
  · rintro ⟨height,r,gap⟩
    obtain ⟨_, lo, hi⟩ := (fence_gap beam height 4 r).1 gap
    omega
  · intro h
    have r : inRange «rabbi-shimon-b-lakish» (beam+1) := ⟨rfl,by omega⟩
    exact ⟨beam+1, r, (fence_gap beam _ _ r).2 ⟨rfl,by omega,by omega⟩⟩

theorem three_sides (beam height : Nat) :
    ¬ fence «rabbi-yose-b-chalafta» beam height 3 ∧
    ¬ fence «rabbi-yudan» beam height 3 := by
  simp [fence]

end Talmud.Enclosures
