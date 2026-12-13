import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 2:5:3. Judah recounts reading before Tarfon while a minor. Rabbi recounts reading before Judah. The replies distinguish witness qualification from independence.
MODEL: Test only these two objections to the evidentiary use of the episodes. Keep the speaker and host separate. No opinion is inferred for Tarfon.
-/
namespace Talmud.ReadingEvidence
open Catalog

structure Example where
  speaker : Person
  host : Person
  competent : Prop
  independent : Prop

def sufficient (x : Example) := x.competent ∧ x.independent

def rejectedAtLydda (x : Example) :=
  x.speaker = «rabbi-yehudah-b-ilai» ∧ x.host = «rabbi-tarfon» ∧ ¬ x.competent

def rejectedAtUsha (x : Example) :=
  x.speaker = «rabi» ∧ x.host = «rabbi-yehudah-b-ilai» ∧ ¬ x.independent

def pooled (x y : Example) :=
  (x.competent ∨ y.competent) ∧ (x.independent ∨ y.independent)

theorem neither (x y : Example) (a : rejectedAtLydda x) (b : rejectedAtUsha y) :
    ¬ (sufficient x ∨ sufficient y) := by
  unfold rejectedAtLydda at a
  unfold rejectedAtUsha at b
  unfold sufficient
  grind

theorem noPooling (x y : Example) :
    (pooled x y ∧ ¬ sufficient x ∧ ¬ sufficient y) ↔
    ((x.competent ∧ ¬ x.independent ∧ ¬ y.competent ∧ y.independent) ∨
     (¬ x.competent ∧ x.independent ∧ y.competent ∧ ¬ y.independent)) := by
  unfold pooled sufficient
  grind

theorem falsePositive (x y : Example)
    (lx : x.speaker = «rabbi-yehudah-b-ilai» ∧ x.host = «rabbi-tarfon» ∧ ¬ x.competent)
    (uy : y.speaker = «rabi» ∧ y.host = «rabbi-yehudah-b-ilai» ∧ ¬ y.independent) :
    (pooled x y ∧ ¬ (sufficient x ∨ sufficient y)) ↔ x.independent ∧ y.competent := by
  unfold pooled sufficient
  grind

end Talmud.ReadingEvidence
