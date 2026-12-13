import VerifiedTalmud.Catalog

/-!
Megillah 15a:2–6. Separate Ulla's inference about fathers and cities
from the baraita about praise and censure, then test a proposed identity
against a list of prophets. Catalog keys refer to textual names.
The hypothesis that two names refer to one person is an interpretation
of those keys in a passage and does not change the catalog.
-/
namespace Talmud.PropheticNames
open Catalog

inductive Place | jerusalem | other deriving DecidableEq

structure Heading where
  fatherNamed : Bool
  location : Option Place

def origin (h : Heading) : Place := h.location.getD .jerusalem

def ullaReading (speaker : Person) (h : Heading) (propheticFather : Bool) (city : Place) :=
  speaker = ulla ∧ h.fatherNamed = propheticFather ∧ origin h = city

theorem origin_away (h : Heading) (f : Bool) :
    ullaReading ulla h f .other ↔
    h.fatherNamed = f ∧ h.location = some .other := by
  cases h with
  | mk b city =>
    cases city with
    | none => simp [ullaReading,origin]
    | some p => cases p <;> simp [ullaReading,origin]

theorem missing_city (f : Bool) :
    ullaReading ulla ⟨f,none⟩ f .jerusalem ∧
    ullaReading ulla ⟨f,some .jerusalem⟩ f .jerusalem := by
  simp [ullaReading,origin]

theorem father_recoverable (a b : Heading) (f : Bool) (x y : Place)
    (ha : ullaReading ulla a f x) (hb : ullaReading ulla b f y) :
    a.fatherNamed = b.fatherNamed := ha.2.1.trans hb.2.1.symm

/- The baraita addresses only cases in which the conduct of the individual
   and the forebears is otherwise unspecified. No actual moral assessment
   follows from these definitions apart from this stated reading rule. -/
inductive Mention | praise | censure deriving DecidableEq
open Mention

def mentionOf (p : Person) : Option Mention :=
  if p = zephaniah then some praise
  else if p = «ismael-b-netaniah-b-elishama» then some censure else none

def inference (p : Person) (obscure : Bool) (son father : Mention) :=
  obscure = true ∧ mentionOf p = some son ∧ father = son

theorem contrasts (x y a b : Mention)
    (h : inference zephaniah true x a)
    (g : inference «ismael-b-netaniah-b-elishama» true y b) :
    x ≠ y ∧ a ≠ b := by
  simp [inference,mentionOf,show «ismael-b-netaniah-b-elishama» ≠ zephaniah by decide] at h g
  grind

theorem cannot_extend (x y : Mention) :
    ¬ inference zephaniah false x y ∧
    ¬ inference «ismael-b-netaniah-b-elishama» false x y := by
  simp [inference]

/- 15a:4–6. The following is a subsequence, omitting names that are
   irrelevant to the collision test. The test requires that a roster
   of separate participants contain no duplicates. -/
def segment (last : Person) :=
  [«barukh-ben-neriah»,daniel,mordekhai,haggai,zechariah,last]

def distinctReading (last : Person) := (segment last).Nodup

theorem collision_test (p : Person) :
    distinctReading p ↔ p ∉ [«barukh-ben-neriah»,daniel,mordekhai,haggai,zechariah] := by
  change ([«barukh-ben-neriah»,daniel,mordekhai,haggai,zechariah] ++ [p]).Nodup ↔ _
  rw [List.nodup_append]
  simp [eq_comm]
  intros
  decide

def proposal (p : Person) := p = mordekhai ∨ p = ezra ∨ p = malachi

theorem survivors (p : Person) :
    (proposal p ∧ distinctReading p) ↔ p = ezra ∨ p = malachi := by
  have m : ¬ distinctReading mordekhai := by unfold distinctReading; decide
  have e : distinctReading ezra := by unfold distinctReading; decide
  have a : distinctReading malachi := by unfold distinctReading; decide
  constructor
  · rintro ⟨h,k⟩
    rcases h with rfl | h
    · exact (m k).elim
    · exact h
  · rintro (rfl | rfl)
    · exact ⟨.inr (.inl rfl),e⟩
    · exact ⟨.inr (.inr rfl),a⟩

theorem list_does_not_select :
    ∃ a b, a ≠ b ∧ (proposal a ∧ distinctReading a) ∧
      (proposal b ∧ distinctReading b) ∧ a = ezra ∧ b = malachi := by
  exact ⟨ezra,malachi,by decide,(survivors _).mpr (.inl rfl),
    (survivors _).mpr (.inr rfl),rfl,rfl⟩

def coeval (year : Person → Nat) (p : Person) :=
  ∀ q ∈ segment p, year q = 2

theorem dates_do_not_distinguish :
    ∃ year, coeval year mordekhai ∧ coeval year ezra ∧ coeval year malachi ∧
      ¬ distinctReading mordekhai := by
  refine ⟨fun _ => 2, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  unfold distinctReading
  decide

/- Testing an additional premise. A concern shared by two passages
   identifies an individual only under a uniqueness hypothesis. -/
theorem exclusive_evidence (theme : Person → Prop) (p : Person)
    (candidates : proposal p ∧ distinctReading p) (matchesTheme : theme p)
    (only : ¬ theme malachi) : p = ezra := by
  exact ((survivors p).mp candidates).resolve_right (fun e => only (e ▸ matchesTheme))

theorem shared_evidence_insufficient :
    ∃ theme : Person → Prop, theme ezra ∧ theme malachi ∧
      ¬ (∀ p, proposal p → distinctReading p → theme p → p = ezra) := by
  refine ⟨fun p => p = ezra ∨ p = malachi, .inl rfl, .inr rfl, ?_⟩
  intro h
  obtain ⟨a,b⟩ := (survivors malachi).mpr (.inr rfl)
  exact (by decide : malachi ≠ ezra) (h _ a b (.inr rfl))
end Talmud.PropheticNames
