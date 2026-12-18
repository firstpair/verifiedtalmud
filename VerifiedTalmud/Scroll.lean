import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.Scroll
open Catalog

/- SOURCE: Megillah 6b:24–27 and Jerusalem Talmud Megillah 1:5:6.
MODELING: Adars are numbered from one. Shevat precedes the first and
Nisan follows the last. Only one or two Adars are admitted.
We follow the catalog's Eliezer ben Yose alias and index the Rabban
Shimon who quotes Rabbi Yose as the second of that name. -/
def months (n : Nat) := n = 1 ∨ n = 2

def parallel (reporter speaker : Person) (n i : Nat) : Prop :=
  reporter = «rabbi-yochanan-b-napacha» ∧ months n ∧
    ((speaker = «rabbi-elazar-b-yose» ∧ i = 1) ∨
     (speaker = «rabban-shimon-b-gamliel-(ii)» ∧ i = n))

def nearNisan (transmitter authority : Person) (n i : Nat) : Prop :=
  transmitter = «rabbi-abahu» ∧ authority = «rabbi-elazar-b-pedat» ∧
    months n ∧ i + 1 = n + 1

private theorem distinctSages :
    «rabbi-elazar-b-yose» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide

def attribution23 : List String := ["אמר", "רבי", "חייא", "בר", "אבין", "אמר", "רבי", "יוחנן", "הלכתא", "כרבן", "שמעון", "בן", "גמליאל", "שאמר", "משום", "רבי", "יוסי"]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution23.drop 9).take 4 = ["כרבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution23.drop 15).take 2 = ["רבי", "יוסי"]) else
  false

theorem common_month (n i : Nat) :
    parallel «rabbi-yochanan-b-napacha» «rabbi-elazar-b-yose» n i ∧
    parallel «rabbi-yochanan-b-napacha» «rabban-shimon-b-gamliel-(ii)» n i ↔
    n = 1 ∧ i = 1 := by
  simp [parallel, months, distinctSages, Ne.symm distinctSages]
  omega

theorem cross_witness (n i : Nat) :
    nearNisan «rabbi-abahu» «rabbi-elazar-b-pedat» n i ↔
    parallel «rabbi-yochanan-b-napacha» «rabban-shimon-b-gamliel-(ii)» n i := by
  simp [nearNisan, parallel, Ne.symm distinctSages]

/- MODELING: Minimize the count of intervening Adars as a calendar
interpretation of placing one redemption next to another. -/
def closest (speaker : Person) (n i : Nat) : Prop :=
  (speaker = «rebbi-tebi» ∨ speaker = «rabbi-helbo») ∧
  months n ∧ 1 ≤ i ∧ i ≤ n ∧ ∀ j, 1 ≤ j → j ≤ n → n - i ≤ n - j

theorem unique_closest (speaker : Person)
    (h : speaker = «rebbi-tebi» ∨ speaker = «rabbi-helbo») (n i : Nat) :
    closest speaker n i ↔ nearNisan «rabbi-abahu» «rabbi-elazar-b-pedat» n i := by
  constructor
  · rintro ⟨_, hm, _, hi, best⟩
    have hn : 1 ≤ n := by unfold months at hm; omega
    have := best n hn (by omega)
    exact ⟨rfl, rfl, hm, by omega⟩
  · rintro ⟨_, _, hm, hi⟩
    refine ⟨h, hm, ?_, by omega, fun j _ _ => by omega⟩
    unfold months at hm
    omega

theorem leap_choice :
    closest «rebbi-tebi» 2 2 ∧ closest «rabbi-helbo» 2 2 ∧
    parallel «rabbi-yochanan-b-napacha» «rabbi-elazar-b-yose» 2 1 ∧
    ¬ closest «rebbi-tebi» 2 1 := by
  rw [unique_closest _ (.inl rfl), unique_closest _ (.inr rfl),
      unique_closest _ (.inl rfl)]
  unfold nearNisan parallel months
  decide

/- SOURCE and DISPUTE: Megillah 6b:13–22. Rav Pappa distinguishes
the special Torah portions from the scroll. Earlier performance of
each item is assumed. This models the remaining obligation alone.
The gifts column uses the proposed linkage of 6b:21 for the first tanna. -/
inductive Observance where | scroll | gifts | portions
  deriving DecidableEq
open Observance
inductive View where | first | named (speaker : Person)
  deriving DecidableEq
open View

def repeats (explainer : Person) (view : View) (task : Observance) : Prop :=
  explainer = «rav-pappa» ∧
    ((view = first ∧ task ≠ portions) ∨ view = named «rabban-shimon-b-gamliel-(ii)»)

theorem separating_task (task : Observance) :
    (repeats «rav-pappa» (named «rabban-shimon-b-gamliel-(ii)») task ∧
    ¬ repeats «rav-pappa» first task) ↔ task = portions := by
  cases task <;> unfold repeats <;> decide

theorem first_adar_suffices (task : Observance) :
    ¬ repeats «rav-pappa» (named «rabbi-elazar-b-yose») task := by
  simp [repeats, distinctSages]

def agreesOn (v w : View) (scope : Observance → Prop) : Prop :=
  ∀ task, scope task → (repeats «rav-pappa» v task ↔ repeats «rav-pappa» w task)

theorem narrowed_scope (scope : Observance → Prop) :
    agreesOn first (named «rabban-shimon-b-gamliel-(ii)») scope ↔ ¬ scope portions := by
  constructor
  · intro h hp
    have := h portions hp
    simp [repeats] at this
  · intro h task ht
    have ne : task ≠ portions := by intro e; exact h (e ▸ ht)
    simp [repeats, ne]

/- SOURCE: Megillah 6b:23, Jerusalem Talmud Megillah 1:5:1–2,8.
A local custom and a formally reported ruling are different sorts
of evidence. Their comparison is confined to repeating the scroll
when a year is intercalated after reading. -/
inductive Evidence where | custom | ruling
  deriving DecidableEq
open Evidence

def testimony (reporter actor : Person) (kind : Evidence) (view : View) : Prop :=
  view = named «rabban-shimon-b-gamliel-(ii)» ∧
  ((reporter = «rebbi-huna-of-sepphoris» ∧ actor = «rebbi-hanina-of-sepphoris» ∧ kind = custom) ∨
   (reporter = «rav-hiyya-b-avin» ∧ actor = «rabbi-yochanan-b-napacha» ∧ kind = ruling))

theorem local_scope (e : Evidence) (v : View) :
    testimony «rebbi-huna-of-sepphoris» «rebbi-hanina-of-sepphoris» e v ↔
    e = custom ∧ v = named «rabban-shimon-b-gamliel-(ii)» := by
  have h : «rebbi-huna-of-sepphoris» ≠ «rav-hiyya-b-avin» := by decide
  simp [testimony, h, and_comm]

theorem same_reading (e f : Evidence) (v w : View)
    (h : testimony «rebbi-huna-of-sepphoris» «rebbi-hanina-of-sepphoris» e v)
    (k : testimony «rav-hiyya-b-avin» «rabbi-yochanan-b-napacha» f w) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (e ≠ f ∧ v = w ∧ repeats «rav-pappa» v scroll) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨rfl, rfl⟩ := (local_scope ..).mp h
  have ne : «rav-hiyya-b-avin» ≠ «rebbi-huna-of-sepphoris» := by decide
  simp [testimony, ne] at k
  simp [k.1, k.2, repeats]

/- The rejected restriction in 1:5:2 requires intercalation to precede
reading. Rabbi Simon in Rabbi Yehoshua ben Levi's name addresses the
reverse order explicitly. We model just those two distinct sequences. -/
def afterReading (reporter authority : Person) (read add : Nat) : Prop :=
  reporter = «rabbi-simon» ∧ authority = «rabbi-yehoshua-b-levi» ∧ read < add

theorem reversed_order (read add : Nat)
    (h : afterReading «rabbi-simon» «rabbi-yehoshua-b-levi» read add) :
    ¬ add < read ∧ repeats «rav-pappa» first scroll ∧
    repeats «rav-pappa» (named «rabban-shimon-b-gamliel-(ii)») scroll ∧
    ¬ repeats «rav-pappa» (named «rabbi-elazar-b-yose») scroll := by
  exact ⟨Nat.not_lt_of_ge (Nat.le_of_lt h.2.2), ⟨rfl, .inl ⟨rfl, by decide⟩⟩,
    ⟨rfl, .inr rfl⟩, first_adar_suffices scroll⟩

end Talmud.Scroll
