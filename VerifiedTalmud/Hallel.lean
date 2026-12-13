import VerifiedTalmud.Catalog

/-!
# Full Hallel, Arakhin 10a:12–10b:9

The annual list concerns an individual completing Hallel. The later
discussion of praise for the Exodus is a separate argument, not another
day to add to that list. We omit partial Hallel and overlapping occasions.
-/

namespace Talmud.Hallel

inductive Place
  | land | diaspora
  deriving DecidableEq

inductive Festival
  | sukkot | hanukkah | passover | shavuot
  deriving DecidableEq

/-- SOURCE: 10a:13. The first run includes the concluding festival.
MODELING: count consecutive festival days from one in each setting. -/
def days : Place → Festival → Nat
  | .land, .sukkot => 8
  | .diaspora, .sukkot => 9
  | _, .hanukkah => 8
  | .land, _ => 1
  | .diaspora, _ => 2

def complete (p : Place) (f : Festival) (d : Nat) : Prop := 1 ≤ d ∧ d ≤ days p f

def total (p : Place) : Nat :=
  days p .sukkot + days p .hanukkah + days p .passover + days p .shavuot

/-- The attribution is an editorial premise, not a historical inference. -/
def transmits (reporter teacher : Person) (count : Place → Festival → Nat) : Prop :=
  reporter = Catalog.«rabbi-yochanan-b-napacha» ∧
  teacher = Catalog.«rabbi-shimon-b-yehotsadak» ∧ count = days

theorem annual_totals :
    transmits Catalog.«rabbi-yochanan-b-napacha» Catalog.«rabbi-shimon-b-yehotsadak» days ∧
    total .land = 18 ∧ total .diaspora = 21 :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem extra_day_iff (f : Festival) (d : Nat) :
    (complete .diaspora f d ∧ ¬ complete .land f d) ↔
      f ≠ .hanukkah ∧ d = days .land f + 1 := by
  cases f <;> simp [complete, days] <;> omega

/-- SOURCE: Arakhin 10b:4–6. Rabbi Abbahu invokes judgment on the
two solemn days. Hanukkah is explained by the miracle. MODELING:
isolate the named occasions, ignoring coincident observances. -/
inductive Occasion
  | roshHashanah | yomKippur | hanukkah

def judgment : Occasion → Option Person
  | .roshHashanah | .yomKippur => some Catalog.«rabbi-abahu»
  | .hanukkah => none

def festivalWithWorkBan : Occasion → Prop
  | .roshHashanah | .yomKippur => True
  | .hanukkah => False

def full : Occasion → Prop
  | .roshHashanah | .yomKippur => False
  | .hanukkah => ∀ d, 1 ≤ d → d ≤ 8 → complete .land .hanukkah d

/-- A festival with a ban on work is neither sufficient nor necessary
for full Hallel. One counterexample to each implication suffices. -/
theorem festival_counterexamples :
    (∃ d, judgment d = some Catalog.«rabbi-abahu» ∧ festivalWithWorkBan d ∧ ¬ full d) ∧
    (∃ d, ¬ festivalWithWorkBan d ∧ full d) :=
  ⟨⟨.roshHashanah, rfl, trivial, id⟩, ⟨.hanukkah, id, fun _ lo hi => ⟨lo, hi⟩⟩⟩

/-- SOURCE: 10b:6–9. Only the two miracles in the objection are compared. -/
inductive Event
  | exodus | purim
  deriving DecidableEq

def ruler : Event → Person
  | .exodus => Catalog.«pharaoh»
  | .purim => Catalog.«ahasuerus»

inductive Era
  | beforeEntry | settled | exiled
  deriving DecidableEq

def era : Event → Era
  | .exodus => .beforeEntry
  | .purim => .exiled

/-- DISPUTE: 10b:7 limits the restriction to the period after entry.
10b:9 restores the earlier permission in exile in answering for Rav Naḥman.
This concerns where a miracle occurred, not where one sings. -/
inductive Geography
  | afterEntry | restoreInExile
  deriving DecidableEq

def eligible (policy : Geography) (whenOccurred : Era) (inLand : Bool) : Prop :=
  inLand = true ∨ whenOccurred = .beforeEntry ∨
    (policy = .restoreInExile ∧ whenOccurred = .exiled)

theorem restoration_iff (e : Era) (inside : Bool) :
    (eligible .restoreInExile e inside ∧ ¬ eligible .afterEntry e inside) ↔
    inside = false ∧ e = .exiled := by
  cases e <;> cases inside <;> simp [eligible]

/-- The Exodus is the challenge Rav Naḥman bar Yitzḥak raises against
treating every miracle abroad alike. -/
def challenge (p : Person) (e : Event) : Prop :=
  p = Catalog.«rav-nahman-b-yitzhak» ∧ e = .exodus

theorem exodus_exception (policy : Geography) :
    ∃ e, challenge Catalog.«rav-nahman-b-yitzhak» e ∧
      ruler e = Catalog.«pharaoh» ∧ eligible policy (era e) false :=
  ⟨.exodus, ⟨rfl, rfl⟩, rfl, Or.inr (Or.inl rfl)⟩

/-- DISPUTE: three independent answers, not three cumulative conditions. -/
inductive Account
  | location | megillah | liberation
  deriving DecidableEq

def speaker : Account → Person
  | .location => Catalog.«rabbi-yitzhak»
  | .megillah => Catalog.«rav-nachman-b-yaakov»
  | .liberation => Catalog.«rava»

/-- MODELING: distinguish a proposal to count the reading as praise
from an answer that simply explains why separate Hallel is absent.
The latter makes no assertion about whether the reading is required. -/
inductive Form
  | separate | reading | noSeparate
  deriving DecidableEq

/-- SOURCE: Rava contrasts freedom from Pharaoh with continuing
subjection to Ahasuerus. Keep that premise specific to these events. -/
def stillSubject : Event → Bool
  | .exodus => false
  | .purim => true

instance (g : Geography) (t : Era) (b : Bool) : Decidable (eligible g t b) := by
  unfold eligible
  infer_instance

def response (a : Account) (e : Event) : Form :=
  match a with
  | .location =>
    if eligible .afterEntry (era e) false then .separate else .noSeparate
  | .megillah => if e = .purim then .reading else .separate
  | .liberation => if stillSubject e then .noSeparate else .separate

theorem separate_iff_exodus (a : Account) (e : Event) :
    response a e = .separate ↔ e = .exodus := by
  cases a <;> cases e <;> decide

theorem megillah_identifies_answer (a : Account) :
    response a .purim = .reading ↔ speaker a = Catalog.«rav-nachman-b-yaakov» := by
  cases a <;> decide

theorem different_reasons_same_result (a b : Account)
    (ha : speaker a = Catalog.«rabbi-yitzhak») (hb : speaker b = Catalog.«rava») :
    a ≠ b ∧ ruler .purim = Catalog.«ahasuerus» ∧
    ∀ e, response a e = response b e := by
  have h₁ : a = .location := by cases a <;> first | rfl | contradiction
  have h₂ : b = .liberation := by cases b <;> first | rfl | contradiction
  subst a b
  exact ⟨by decide, rfl, fun e => by cases e <;> decide⟩

end Talmud.Hallel
