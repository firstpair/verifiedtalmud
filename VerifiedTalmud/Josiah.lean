import VerifiedTalmud.Catalog

/-!
# Horayot 11b:10–18 and 12a:1–3

MODELING: the succession as read in this sugya. The identifications
of Joḥanan with Jehoahaz and Shallum with Zedekiah are local to
Rabbi Yoḥanan's reading. No global identity between names is asserted.
-/

namespace Talmud.Josiah
open Catalog
set_option autoImplicit false

/-- SOURCE: 11b:15–17. Ages at a common instant and relative accession
times, with no absolute dates or reign lengths. -/
structure Sequence where
  age : Person → Nat
  accession : Person → Nat
  gap : age «jehoiakim» = age «jehoahaz-of-judah» + 2
  first : accession «jehoahaz-of-judah» < accession «jehoiakim»
  next : accession «jehoiakim» < accession «jehoiachin»
  last : accession «jehoiachin» < accession «zedekiah»

/-- MODELING: the gap and succession fix no absolute ages. Values
off the observed pair and the four accessions are immaterial. -/
theorem ages_underdetermined (age : Nat) :
    ∃ t : Sequence, t.age «jehoahaz-of-judah» = age ∧
      t.age «jehoiakim» = age + 2 := by
  let f := fun p : Person => if p = «jehoiakim» then age + 2 else age
  let g := fun p : Person => if p = «jehoahaz-of-judah» then 1 else
    if p = «jehoiakim» then 2 else if p = «jehoiachin» then 3 else 4
  refine ⟨⟨f, g, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [f, g, «jehoahaz-of-judah», «jehoiakim», «jehoiachin», «zedekiah»]

/-- Josiah's sons as distinguished from the intervening grandson.
The order in this list is immaterial to membership. -/
def son (father child : Person) : Bool :=
  father == «josiah» &&
    [«jehoahaz-of-judah», «jehoiakim», «zedekiah»].contains child

def firstAmongSons (t : Sequence) (father heir : Person) : Prop :=
  son father heir = true ∧
    ∀ other, son father other = true → t.accession heir ≤ t.accession other

theorem royal_firstborn (t : Sequence) :
    firstAmongSons t «josiah» «jehoahaz-of-judah» ∧
    son «josiah» «jehoiakim» = true ∧ t.age «jehoahaz-of-judah» < t.age «jehoiakim» := by
  have h := t.first
  have k := t.next
  have l := t.last
  have g := t.gap
  refine ⟨⟨by decide, ?_⟩, by decide, by omega⟩
  intro other ho
  simp [son] at ho
  rcases ho with rfl | rfl | rfl <;> omega

/-- MODELING: conditional priority used in the Gemara's comparison
with Jehoram. Limit the test to the two brothers at the first vacancy. -/
def priority (t : Sequence) (fit : Person → Prop) (father elder younger : Person) : Prop :=
  son father elder = true → son father younger = true →
  t.age younger < t.age elder → fit elder → t.accession elder < t.accession younger

theorem conditional_priority (t : Sequence) (fit : Person → Prop) :
    priority t fit «josiah» «jehoiakim» «jehoahaz-of-judah» ↔ ¬ fit «jehoiakim» := by
  have h := royal_firstborn t
  exact ⟨fun hp hf => Nat.lt_asymm t.first (hp h.2.1 h.1.1 h.2.2 hf),
    fun hn _ _ _ hf => False.elim (hn hf)⟩

theorem later_reign (t : Sequence) (fit : Person → Prop)
    (h : priority t fit «josiah» «jehoiakim» «jehoahaz-of-judah») :
    ¬ fit «jehoiakim» ∧
    t.accession «jehoahaz-of-judah» < t.accession «jehoiakim» ∧
    t.accession «jehoiakim» < t.accession «zedekiah» :=
  ⟨(conditional_priority t fit).mp h, t.first, Nat.lt_trans t.next t.last⟩

/-- SOURCE: 11b:17. Count predecessors after Josiah. Filtering
by generation leaves a shorter list. -/
def earlier (king : Person) : List Person :=
  [«jehoahaz-of-judah», «jehoiakim», «jehoiachin», «zedekiah»].takeWhile (· != king)

theorem missing_generation (p : Person) :
    ((earlier «zedekiah»).filter (· != p) =
      (earlier «zedekiah»).filter (son «josiah»)) ↔ p = «jehoiachin» := by
  change ([«jehoahaz-of-judah», «jehoiakim», «jehoiachin»].filter (· != p) =
    [«jehoahaz-of-judah», «jehoiakim»]) ↔ p = «jehoiachin»
  by_cases h : p = «jehoiachin»
  · subst p
    decide
  · have hne : («jehoiachin» != p) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [List.filter, hne, h]
    split <;> split <;> decide

/-- SOURCE: 11b:10,12. Cases the baraita gives for a contested
succession. Only the hereditary case is considered here. -/
def challenge (heir rival : Person) : Prop :=
  (heir = «king-solomon» ∧ rival = «adoniah») ∨
  (heir = «joash-(king-of-judah)» ∧ rival = «athaliah») ∨
  (heir = «jehoahaz-of-judah» ∧ rival = «jehoiakim»)

def requires (teacher heir : Person) : Prop :=
  teacher = «rav-pappa» ∧ ∃ rival, challenge heir rival

theorem named_challenges (rival : Person) :
    (challenge «king-solomon» rival ↔ rival = «adoniah») ∧
    (challenge «joash-(king-of-judah)» rival ↔ rival = «athaliah») ∧
    (challenge «jehoahaz-of-judah» rival ↔ rival = «jehoiakim») := by
  simp [challenge, «king-solomon», «joash-(king-of-judah)», «jehoahaz-of-judah»]

/-- SOURCE: 12a:1–3. The sacred oil was hidden with the Ark.
MODELING: no later recovery before Jehoahaz's accession. Consider
only the two oils mentioned in the discussion. -/
inductive Oil where
  | sacred | balsam
  deriving DecidableEq

def available (keeper : Person) (hidden event : Nat) (oil : Oil) : Prop :=
  oil = .balsam ∨ (oil = .sacred ∧ ¬ (keeper = «josiah» ∧ hidden ≤ event))

theorem anointing_without_sacred_oil (t : Sequence) (hidden : Nat)
    (before : hidden < t.accession «jehoahaz-of-judah») :
    requires «rav-pappa» «jehoahaz-of-judah» ∧
    ∀ oil, available «josiah» hidden (t.accession «jehoahaz-of-judah») oil ↔
      oil = .balsam := by
  refine ⟨⟨rfl, «jehoiakim», (named_challenges _).2.2.mpr rfl⟩, ?_⟩
  simp [available, Nat.le_of_lt before]

end Talmud.Josiah
