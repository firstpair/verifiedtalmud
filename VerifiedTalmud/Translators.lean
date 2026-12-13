import VerifiedTalmud.Catalog

namespace Talmud.Translators
open Catalog

/- SOURCE: Jerusalem Megillah 1:9:15 and Megillah 9a:11–9b:3.
MODELING: one entry per biblical locus, in each witness's order.
The two occurrences of זאטוטי count separately. Creation of male and
female is aligned by theme without assigning a verse to the Yerushalmi.
The hare and its explanation count as one entry. These are reports
of renderings in Hebrew, without a claim about any Greek manuscript. -/
inductive Witness where | jerusalem | babylon
  deriving DecidableEq
open Witness
inductive Locus where
  | beginning | make | male | rest | descent | laughter | anger | journey
  | residence | youths | nobles | hare | property | light | worship
  deriving DecidableEq
open Locus

def entries (king : Person) (w : Witness) : List Locus :=
  if king = «king-ptolemy» then
    match w with
    | jerusalem => [beginning, make, male, rest, descent, laughter, anger,
        journey, residence, hare, property, light, worship]
    | babylon => [beginning, make, rest, male, descent, laughter, anger,
        journey, residence, youths, nobles, property, light, worship, hare]
  else []

theorem counts :
    (entries «king-ptolemy» jerusalem).length = 13 ∧
    (entries «king-ptolemy» babylon).length = 15 ∧
    (entries «king-ptolemy» jerusalem).Nodup ∧
    (entries «king-ptolemy» babylon).Nodup := by decide

theorem extra_loci (l : Locus) :
    l ∈ entries «king-ptolemy» babylon ∧ l ∉ entries «king-ptolemy» jerusalem ↔
    l = youths ∨ l = nobles := by
  cases l <;> decide

theorem containment (l : Locus) :
    l ∈ entries «king-ptolemy» jerusalem → l ∈ entries «king-ptolemy» babylon := by
  cases l <;> decide

/-- Keep the original Bavli order when projecting onto the shared entries. -/
def shared (king : Person) : List Locus :=
  (entries king babylon).filter fun l => (entries king jerusalem).contains l

theorem order_matters :
    (shared «king-ptolemy»).length = 13 ∧
    shared «king-ptolemy» ≠ entries «king-ptolemy» jerusalem ∧
    (shared «king-ptolemy»).take 4 = [beginning, make, rest, male] ∧
    (entries «king-ptolemy» jerusalem).take 4 = [beginning, make, male, rest] := by decide

theorem remaining_order :
    let keep := fun l : Locus => decide (l ≠ male ∧ l ≠ hare)
    (shared «king-ptolemy»).filter keep =
      (entries «king-ptolemy» jerusalem).filter keep ∧
    ((shared «king-ptolemy»).filter keep).length = 11 := by decide

/- SOURCE: selected features only. 9a:13 gives בראו and explicitly
excludes בראם, whereas 1:9:15 reads זכר ונקוביו בראם. At Exodus 12:40
both include lands beyond Egypt but give different durations. -/
inductive Kin where | mother | wife
  deriving DecidableEq
open Kin

structure Reading where
  objectForm : String
  otherLands : Bool
  years : Nat
  animalTerm : String
  relative : Kin

def variants (king : Person) (w : Witness) (r : Reading) : Prop :=
  king = «king-ptolemy» ∧ r = match w with
    | jerusalem => ⟨"בראם", true, 30 + 400, "צעירת הרגלים", mother⟩
    | babylon => ⟨"בראו", true, 400, "צעירת הרגלים", wife⟩

theorem years_gap (j b : Reading) (hj : variants «king-ptolemy» jerusalem j)
    (hb : variants «king-ptolemy» babylon b) :
    j.otherLands = true ∧ b.otherLands = true ∧ j.years = b.years + 30 := by
  rw [hj.2, hb.2]
  decide

theorem same_term (j b : Reading) (hj : variants «king-ptolemy» jerusalem j)
    (hb : variants «king-ptolemy» babylon b) :
    j.animalTerm = b.animalTerm ∧ j.relative = mother ∧ b.relative = wife ∧
    j.relative ≠ b.relative := by
  rw [hj.2, hb.2]
  decide

theorem distinguish (v w : Witness) (r s : Reading)
    (hr : variants «king-ptolemy» v r) (hs : variants «king-ptolemy» w s) :
    (r.objectForm = s.objectForm ↔ v = w) ∧
    (r.years = s.years ↔ v = w) ∧ (r.relative = s.relative ↔ v = w) := by
  rw [hr.2, hs.2]
  cases v <;> cases w <;> decide

theorem incompatible (r : Reading) (h : variants «king-ptolemy» jerusalem r) :
    ¬ variants «king-ptolemy» babylon r := by
  intro k
  have := (years_gap r r h k).2.2
  omega

/- MODELING: The Bavli reports 72 elders in separate rooms agreeing
on a rendering of the Torah of Moses. We encode their agreement as
equality at the listed loci, not as a consequence of isolation.
No number of translators is supplied by Jerusalem Megillah 1:9:15. -/
abbrev Answers := Fin 72 → Locus → String

def accord (king teacher : Person) (a : Answers) : Prop :=
  king = «king-ptolemy» ∧ teacher = moses ∧
  ∀ i j l, l ∈ entries king babylon → a i l = a j l

theorem one_reference (a : Answers) (i : Fin 72) :
    accord «king-ptolemy» moses a ↔
    ∀ j l, l ∈ entries «king-ptolemy» babylon → a j l = a i l := by
  constructor
  · exact fun h j l hl => h.2.2 j i l hl
  · exact fun h => ⟨rfl, rfl, fun j k l hl => (h j l hl).trans (h k l hl).symm⟩

theorem common_subset (a : Answers) (h : accord «king-ptolemy» moses a)
    (i j : Fin 72) (l : Locus) (hl : l ∈ entries «king-ptolemy» jerusalem) :
    a i l = a j l :=
  h.2.2 i j l (containment l hl)

/-- An invented disagreement at Exodus 24:5 tests the converse. -/
theorem incomplete_test :
    ∃ a : Answers,
      (∀ i j l, l ∈ entries «king-ptolemy» jerusalem → a i l = a j l) ∧
      ¬ accord «king-ptolemy» moses a := by
  refine ⟨fun i l => if l = youths ∧ i = 0 then "A" else "B", ?_, ?_⟩
  · intro i j l hl
    have ne : l ≠ youths := by
      intro eq
      subst l
      exact (show youths ∉ entries «king-ptolemy» jerusalem by decide) hl
    simp [ne]
  · intro h
    have := h.2.2 0 1 youths (by decide)
    exact (by decide : ¬ ((if youths = youths ∧ (0 : Fin 72) = 0 then "A" else "B") =
      (if youths = youths ∧ (1 : Fin 72) = 0 then "A" else "B"))) this

end Talmud.Translators
