import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 74b:12–19, 75a:1–4. A sharecropper performed three
waterings. Rain made the fourth unnecessary. Rav Yosef and Rabbah
differ on the resulting share. Then the Gemara presents two versions
of Rava's inference from Hillel's ordinance. Both invite objections.
Do not identify Rabbah with Rava or collapse the two possible
attributions of the objections.
MODELING: Use exact integral units for the crop. In the second
discussion model three transactions only. The absent purchaser
is avoiding receipt. Hillel's case concerns a deposit in the chamber
under a special ordinance. The other two are ordinary in-person
tenders for the full amount. No transfer of the ordinance is assumed.
-/

namespace Talmud.ConditionalTender
open Catalog

def share (sage : Person) (crop worker : Nat) :=
  (sage = «rav-yosef-b-chiyya» ∧ 4*worker = crop) ∨
  (sage = «rabbah-b-nachmani» ∧ 3*worker = crop)

theorem comparable_units (crop : Nat) :
    (∃ x y, share «rav-yosef-b-chiyya» crop x ∧ share «rabbah-b-nachmani» crop y) ↔
    crop % 12 = 0 := by
  simp [share, «rav-yosef-b-chiyya», «rabbah-b-nachmani»]
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    omega
  · intro h
    exact ⟨⟨crop/4, by omega⟩, ⟨crop/3, by omega⟩⟩

theorem premium (crop x y : Nat)
    (j : share «rav-yosef-b-chiyya» crop x) (r : share «rabbah-b-nachmani» crop y) :
    12*(y-x) = crop ∧ (y > x ↔ crop > 0) := by
  simp [share, «rav-yosef-b-chiyya», «rabbah-b-nachmani»] at j r
  omega

theorem identify_crop (crop x y gain : Nat)
    (j : share «rav-yosef-b-chiyya» crop x) (r : share «rabbah-b-nachmani» crop y)
    (h : y-x = gain) : crop = 12*gain ∧ x = 3*gain ∧ y = 4*gain := by
  simp [share, «rav-yosef-b-chiyya», «rabbah-b-nachmani»] at j r
  omega

/-- Test the attempted analogy in 74b:14. The proposed reason is
economic benefit for irrigation, an imposed personal burden for the
return of a particular coat. These assumptions are local to 74b:16. -/
def adequate (sage : Person) (performed benefitGoal needGone : Prop) :=
  performed ∨ (sage = «rabbah-b-nachmani» ∧ benefitGoal ∧ needGone)

theorem economic_exception (p b n : Prop) :
    (adequate «rabbah-b-nachmani» p b n ∧ ¬ adequate «rav-yosef-b-chiyya» p b n) ↔
    ¬ p ∧ b ∧ n := by
  simp [adequate, «rabbah-b-nachmani», «rav-yosef-b-chiyya»]
  grind

theorem analogy_fails (n : Prop) :
    adequate «rabbah-b-nachmani» False True True ∧
    ¬ adequate «rabbah-b-nachmani» False False n ∧
    ¬ adequate «rav-yosef-b-chiyya» False False n := by
  simp [adequate]

inductive Tender where
  | willing | refused | absent
  deriving DecidableEq
open Tender

/-- These are candidate ordinary rules, not the special ordinance.
The flag selects the second version when true. -/
def ordinary (speaker : Person) (second : Bool) (t : Tender) :=
  speaker = «rava» ∧ (t = willing ∨ (second = true ∧ t = refused))

def after (lawmaker : Person) (rule : Tender → Prop) (t : Tender) :=
  rule t ∨ (lawmaker = «hillel» ∧ t = absent)

def explains (lawmaker : Person) (rule : Tender → Prop) :=
  rule willing ∧ ¬ rule absent ∧ after lawmaker rule absent

theorem both_fit (version : Bool) :
    explains «hillel» (ordinary «rava» version) := by
  simp [explains, after, ordinary]

theorem ordinance_effect (version : Bool) (t : Tender) :
    (after «hillel» (ordinary «rava» version) t ∧ ¬ ordinary «rava» version t) ↔
    t = absent := by
  cases t <;> simp [after, ordinary]

theorem distinguishing_case (t : Tender) :
    (¬ (ordinary «rava» false t ↔ ordinary «rava» true t)) ↔ t = refused := by
  cases t <;> simp [ordinary]

theorem complete_alternatives (f : Tender → Prop) (h : explains «hillel» f) :
    ∃ version : Bool, ∀ t, f t ↔ ordinary «rava» version t := by
  by_cases yes : f refused
  · refine ⟨true, ?_⟩
    intro t
    cases t <;> simp [ordinary, h.1, h.2.1, yes]
  · refine ⟨false, ?_⟩
    intro t
    cases t <;> simp [ordinary, h.1, h.2.1, yes]

/-- The objection to either inference supplies a compatible rule
with the opposite result for an unwilling recipient who is present. -/
def objection (attributed : Person) (alternate : Bool) (version : Bool)
    (proposed : Tender → Prop) :=
  attributed = (if alternate then «rav-shimi-b-ashi» else «rav-pappa») ∧
  explains «hillel» proposed ∧ ¬ (proposed refused ↔ ordinary «rava» version refused)

theorem opposite_version (alternate version : Bool) :
    objection (if alternate then «rav-shimi-b-ashi» else «rav-pappa»)
      alternate version (ordinary «rava» (!version)) := by
  refine ⟨rfl, both_fit _, ?_⟩
  cases version <;> simp [ordinary]

theorem forced_countermodel (alternate version : Bool) (f : Tender → Prop)
    (h : objection (if alternate then «rav-shimi-b-ashi» else «rav-pappa»)
      alternate version f) :
    explains «hillel» f ∧ (∀ t, f t ↔ ordinary «rava» (!version) t) := by
  obtain ⟨v,hv⟩ := complete_alternatives f h.2.1
  have distinct : v ≠ version := by
    intro e
    apply h.2.2
    rw [← e]
    exact hv refused
  have eq : v = !version := by
    cases v <;> cases version <;> simp_all
  exact ⟨h.2.1, eq ▸ hv⟩

end Talmud.ConditionalTender
