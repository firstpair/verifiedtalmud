import VerifiedTalmud.Catalog

namespace Talmud.Myrtle
open Catalog

/- SOURCE: Jerusalem Sukkah 3:4:1–2. Rabbi Yishmael requires
three myrtles, of which one must be intact. Rabbi Tarfon adds
"even all three" truncated. Rabbi Akiva compares the counts
to the single palm and citron. The exchange with Rabbi Haggai
attributes the difference to whether a truncated branch is
splendid.

MODELING: k independent bundles, no reuse, interchangeable
branches, all other requirements satisfied. For Rabbi Akiva
compare counts alone, without supplying a truncation opinion. -/
def stock (p : Person) (k myrtles willows : Nat) :=
  (p = Person.akiva ∧ k ≤ myrtles ∧ k ≤ willows) ∨
  (p = «rabbi-yishmael-b-elisha» ∧ 3*k ≤ myrtles ∧ 2*k ≤ willows)

theorem count_gap (k m w : Nat) :
    (stock Person.akiva k m w ∧ ¬ stock «rabbi-yishmael-b-elisha» k m w) ↔
      k ≤ m ∧ k ≤ w ∧ (m < 3*k ∨ w < 2*k) := by
  have ne : Person.akiva ≠ «rabbi-yishmael-b-elisha» := by decide
  simp [stock,ne,Ne.symm ne]
  omega

def permits (p : Person) (k clipped : Nat) :=
  (p = «rabbi-yishmael-b-elisha» ∧ clipped ≤ 2*k) ∨
  (p = «rabbi-tarfon» ∧ clipped ≤ 3*k)

def possible (p : Person) (k intact cut : Nat) :=
  ∃ n, n ≤ cut ∧ permits p k n ∧ 3*k ≤ intact + n

theorem intact_bound (k i c : Nat) :
    possible «rabbi-yishmael-b-elisha» k i c ↔ k ≤ i ∧ 3*k ≤ i+c := by
  have ne : «rabbi-yishmael-b-elisha» ≠ «rabbi-tarfon» := by decide
  simp [possible,permits,ne]
  constructor
  · rintro ⟨n,h⟩
    omega
  · intro h
    exact ⟨3*k-i,by omega,by omega,by omega⟩

theorem total_bound (k i c : Nat) :
    possible «rabbi-tarfon» k i c ↔ 3*k ≤ i+c := by
  have ne : «rabbi-tarfon» ≠ «rabbi-yishmael-b-elisha» := by decide
  simp [possible,permits,ne]
  constructor
  · rintro ⟨n,h⟩
    omega
  · intro h
    exact ⟨3*k-i,by omega,by omega,by omega⟩

theorem what_tarfon_adds (k i c : Nat) :
    (possible «rabbi-tarfon» k i c ∧ ¬ possible «rabbi-yishmael-b-elisha» k i c) ↔
      3*k ≤ i+c ∧ i < k := by
  rw [total_bound,intact_bound]
  omega

theorem minimum_repair (k i c add : Nat)
    (h : possible «rabbi-tarfon» k i c) :
    possible «rabbi-yishmael-b-elisha» k (i+add) c ↔ k-i ≤ add := by
  rw [total_bound] at h
  rw [intact_bound]
  omega

/- SOURCE: :3 distinguishes blessing wording from frequency.
Use "specific" for naming the observance, and "elders" as its
alternative. Lulav below concerns days after the first.
The two a fortiori arguments impose the same implication.
Do not infer the converse for Rabbi Yohanan. -/
def wording (p : Person) (lamp lulav : Prop) :=
  (lamp → lulav) ∧
  ((p = rav ∧ lamp) ∨ (p = «rabbi-yehoshua-b-levi» ∧ ¬ lulav) ∨
    (p = «rabbi-yochanan-b-napacha» ∧ lulav))

theorem opposite_inferences (lamp lulav : Prop) :
    (wording rav lamp lulav ↔ lamp ∧ lulav) ∧
    (wording «rabbi-yehoshua-b-levi» lamp lulav ↔ ¬ lamp ∧ ¬ lulav) := by
  simp [wording,rav,«rabbi-yehoshua-b-levi»,«rabbi-yochanan-b-napacha»]
  grind

theorem open_lamp (lamp : Prop) :
    wording «rabbi-yochanan-b-napacha» lamp True ∧
    (wording rav lamp True ↔ lamp) := by
  rw [(opposite_inferences lamp True).1]
  simp [wording]

end Talmud.Myrtle
