import VerifiedTalmud.Catalog

/-!
Horayot 13a:10–16. Compare two uses of precedence. The named royal
example is used for the three offices in 13a:11–12. It is not a rule
for resolving multiple offices held by one person. A lower numerical
rank means earlier precedence. Ranks are not years or verse numbers.
-/
namespace Talmud.Precedence
open Catalog

abbrev Rank := Person → Nat

def precedents (r : Rank) (king priest prophet : Person) :=
  r king < r priest ∧ r priest < r prophet

theorem implied_order (r : Rank)
    (h : precedents r «king-david» «zadok-the-priest» natan) :
    r «king-david» + 2 ≤ r natan := by
  unfold precedents at h
  omega

theorem middle_place (r : Rank)
    (h : precedents r «king-david» «zadok-the-priest» natan)
    (tight : r natan = r «king-david» + 2) :
    r «zadok-the-priest» = r «king-david» + 1 := by
  unfold precedents at h
  omega

def positions (k p n : Nat) : Rank := fun x =>
  if x = «king-david» then k else if x = «zadok-the-priest» then p else n

theorem realizes (a b c : Nat) :
    precedents (positions a b c) «king-david» «zadok-the-priest» natan ↔ a < b ∧ b < c := by
  simp [precedents,positions,show «zadok-the-priest» ≠ «king-david» by decide,
    show natan ≠ «king-david» by decide, show natan ≠ «zadok-the-priest» by decide]

theorem neither_comparison_alone :
    (∃ r : Rank, r «king-david» < r «zadok-the-priest» ∧ r natan < r «king-david») ∧
    (∃ r : Rank, r «zadok-the-priest» < r natan ∧ r natan < r «king-david») :=
  ⟨⟨positions 1 2 0,by decide⟩,⟨positions 2 0 1,by decide⟩⟩

theorem scholar_before_all (r : Rank) (scholar : Nat)
    (h : precedents r «king-david» «zadok-the-priest» natan)
    (s : scholar < r «king-david») :
    ∀ p ∈ [«king-david»,«zadok-the-priest»,natan], scholar < r p := by
  unfold precedents at h
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl <;> omega

/- 13a:15–16. Track which of two offices is given protection. For the
   burial duty, this is the one that remains eligible to substitute.
   This choice of orientation avoids reversing the answer twice. -/
inductive Office | deputy | anointed deriving DecidableEq
inductive Issue | substitution | preservation deriving DecidableEq
open Office Issue

def report (speaker : Person) (i : Issue) (protectedOffice : Office) :=
  (speaker = «mar-zutra-b-rav-nachman» ∧ i = substitution ∧ protectedOffice = deputy) ∨
  (speaker = «ravina-(i)» ∧ i = preservation ∧ protectedOffice = anointed)

def fits (choice : Issue → Office) :=
  report «mar-zutra-b-rav-nachman» substitution (choice substitution) ∧
  report «ravina-(i)» preservation (choice preservation)

theorem no_fixed_precedence (office : Office) :
    ¬ (report «mar-zutra-b-rav-nachman» substitution office ∧
       report «ravina-(i)» preservation office) := by
  cases office <;> simp [report]

def contextual : Issue → Office
  | substitution => deputy
  | preservation => anointed

theorem unique_resolution (choice : Issue → Office) :
    fits choice ↔ choice = contextual := by
  simp [fits,report]
  constructor
  · rintro ⟨h,k⟩
    funext i
    cases i <;> assumption
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem recovers_issue (i j : Issue) (x : Office)
    (a : report «mar-zutra-b-rav-nachman» i x ∨ report «ravina-(i)» i x)
    (b : report «mar-zutra-b-rav-nachman» j x ∨ report «ravina-(i)» j x) :
    i = j := by
  unfold report at *
  grind
end Talmud.Precedence
