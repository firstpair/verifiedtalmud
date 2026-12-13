import VerifiedTalmud.Catalog

namespace Talmud.Portions
open Catalog

/- SOURCE: Keritot 17b:6–11. The first reading includes a single
uncertain piece. On Hiyya bar Rav's reading the later two-piece
case explains the first clause. Test only those two configurations. -/
inductive Setup where | single | pair | smallOther | priorRemoval
  deriving DecidableEq
open Setup

def initial (speaker : Person) (c : Setup) : Prop :=
  (speaker = «rav-assi» ∧ (c = single ∨ c = pair)) ∨
  (speaker = «rav-hiyya-b-rav» ∧ c = pair)

theorem opening (c : Setup) (inScope : c = single ∨ c = pair) :
    (initial «rav-assi» c ∧ ¬ initial «rav-hiyya-b-rav» c) ↔ c = single := by
  rcases inScope with rfl | rfl <;> unfold initial <;> decide

theorem later_clause :
    initial «rav-assi» pair ∧ initial «rav-hiyya-b-rav» pair ∧
    ¬ (∀ c, initial «rav-assi» c ↔ initial «rav-hiyya-b-rav» c) := by
  refine ⟨by unfold initial; decide, by unfold initial; decide, ?_⟩
  intro h
  exact (show ¬ initial «rav-hiyya-b-rav» single by unfold initial; decide)
    ((h single).mp (by unfold initial; decide))

/- DISPUTE: 17b:12–13,20–23 and 18a:3–6. Each explainer addresses
Rav's view. The last parameter is an arbitrary completion for the
unstated Nahman verdict on the undersized alternative. Conclusions
independent of it are quantified over both possible completions.
For the purpose of identifying a remaining piece, treat it as
available at the moment of the relevant act. -/
def test (teacher explainer : Person) (openCase : Bool) (c : Setup) : Prop :=
  teacher = rav ∧
  ((explainer = rava ∧ c = pair) ∨
   (explainer = «rav-zera» ∧ (c = pair ∨ c = smallOther)) ∨
   (explainer = «rav-nachman-b-yaakov» ∧
    (c = pair ∨ c = priorRemoval ∨ (openCase = true ∧ c = smallOther))))

theorem baseline (u : Bool) (c : Setup) (h : c = single ∨ c = pair) :
    (test rav rava u c ↔ c = pair) ∧
    (test rav «rav-zera» u c ↔ c = pair) ∧
    (test rav «rav-nachman-b-yaakov» u c ↔ c = pair) := by
  rcases h with rfl | rfl <;> cases u <;> unfold test <;> decide

theorem identifiable_remainder (u : Bool) (c : Setup) :
    (test rav «rav-zera» u c ∧ ¬ test rav rava u c) ↔ c = smallOther := by
  cases c <;> cases u <;> unfold test <;> decide

theorem previously_established (u : Bool) (c : Setup) :
    (test rav «rav-nachman-b-yaakov» u c ∧ ¬ test rav «rav-zera» u c) ↔
    c = priorRemoval := by
  cases c <;> cases u <;> unfold test <;> decide

theorem missing_verdict (c : Setup) :
    (test rav «rav-nachman-b-yaakov» true c ∧
     ¬ test rav «rav-nachman-b-yaakov» false c) ↔ c = smallOther := by
  cases c <;> unfold test <;> decide

def separates (u : Bool) (suite : Setup → Prop) (p q : Person) : Prop :=
  ∃ c, suite c ∧ ¬ (test rav p u c ↔ test rav q u c)

theorem complete_comparison (suite : Setup → Prop) :
    (∀ u, separates u suite rava «rav-zera» ∧
      separates u suite «rav-zera» «rav-nachman-b-yaakov» ∧
      separates u suite rava «rav-nachman-b-yaakov») ↔
      suite smallOther ∧ suite priorRemoval := by
  constructor
  · intro h
    obtain ⟨x, hx, dx⟩ := (h true).1
    obtain ⟨y, hy, dy⟩ := (h true).2.1
    have ex : x = smallOther := by
      cases x <;> first | rfl | exact (dx (by unfold test; decide)).elim
    have ey : y = priorRemoval := by
      cases y <;> first | rfl | exact (dy (by unfold test; decide)).elim
    exact ⟨ex ▸ hx, ey ▸ hy⟩
  · rintro ⟨hx, hy⟩ u
    exact ⟨⟨smallOther, hx, by cases u <;> unfold test <;> decide⟩,
      ⟨priorRemoval, hy, by cases u <;> unfold test <;> decide⟩,
      ⟨priorRemoval, hy, by cases u <;> unfold test <;> decide⟩⟩

/- SOURCE: 18a:13–15 distinguishes a voluntary offering from
the earlier obligation. Rav Ashi invokes the advice given to Bava
ben Buta to wait for a new doubt. His own willingness is separate. -/
def waiting (explainer subject : Person) (newDoubt : Bool) :=
  explainer = «rav-ashi» ∧ subject = «bava-b-buta» ∧ newDoubt = true

def unrestricted (teacher : Person) (_ : Bool) := teacher = Person.eliezer

theorem after_atonement (fresh : Bool) :
    (unrestricted Person.eliezer fresh ∧ ¬ waiting «rav-ashi» «bava-b-buta» fresh) ↔
    fresh = false := by
  cases fresh <;> unfold unrestricted waiting <;> decide

theorem permission_distinct (u : Bool) :
    waiting «rav-ashi» «bava-b-buta» true ∧
    ¬ test rav rava u single ∧ ¬ test rav «rav-zera» u single := by
  cases u <;> unfold waiting test <;> decide

/- SOURCE: 18a:16. Test just the order of consumption of a known
mixed pair. No attribution of the anonymous view to a named explainer. -/
def orderRule (teacher : Option Person) (ateFirst : Bool) : Prop :=
  (teacher = none ∧ ateFirst = true) ∨ teacher = some rabi

theorem disputed_order (first : Bool) :
    (orderRule (some rabi) first ∧ ¬ orderRule none first) ↔ first = false := by
  cases first <;> unfold orderRule <;> decide

theorem outcome_alignment (first u : Bool) :
    let c := if first then pair else priorRemoval
    (orderRule (some rabi) first ↔ test rav «rav-nachman-b-yaakov» u c) ∧
    (orderRule none first ↔ test rav «rav-zera» u c) := by
  cases first <;> cases u <;> unfold orderRule test <;> decide

end Talmud.Portions
