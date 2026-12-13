import VerifiedTalmud.Catalog

namespace Talmud.VineyardKinds
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Kilayim 5:7:1–5. All predicates are relative
to a named legal question. The word "grass" does not assign a
permanent, cross-context botanical class. -/

/-- Rabbi Abbahu adduces the practice in Arabia for Rabbi Eliezer.
Compare a witness anywhere to established practice at home as one
possible reading of the Sages' standard. A retained plant is assumed. -/
inductive Scope where | anywhere | localOnly
  deriving DecidableEq

def exposition : Scope → Option (Person × Person)
  | .anywhere => some («rabbi-abahu», «rabbi-eliezer-b-hyrcanus»)
  | .localOnly => none

def kept (v : Scope) (custom : Nat → Prop) (home : Nat) : Prop :=
  match v with
  | .anywhere => ∃ place, custom place
  | .localOnly => custom home

theorem regional_objection (v : Scope)
    (h : exposition v = some («rabbi-abahu», «rabbi-eliezer-b-hyrcanus»))
    (use : Nat → Prop) (home : Nat) :
    (kept v use home ∧ ¬ kept .localOnly use home) ↔
      ¬ use home ∧ ∃ other, other ≠ home ∧ use other := by
  cases v <;> simp [exposition,kept] at *
  constructor
  · rintro ⟨⟨i,k⟩,no⟩
    exact ⟨no,i,fun e => no (e ▸ k),k⟩
  · rintro ⟨no,i,_,k⟩
    exact ⟨⟨i,k⟩,no⟩

theorem always_agree (use : Nat → Prop) :
    (∀ home, kept .anywhere use home ↔ kept .localOnly use home) ↔
      (∀ i, use i) ∨ (∀ i, ¬ use i) := by
  unfold kept
  constructor
  · intro all
    by_cases h : ∃ i, use i
    · exact Or.inl fun i => (all i).mp h
    · exact Or.inr fun i k => h ⟨i,k⟩
  · rintro (all | none) i
    · exact ⟨fun _ => all i,fun h => ⟨i,h⟩⟩
    · exact ⟨fun ⟨j,k⟩ => False.elim (none j k),fun h => ⟨i,h⟩⟩

/-- 5:7:1,4. Artichoke and thorn (אטד) occur together in the
blessing list but on opposite sides of the vineyard question. -/
inductive Plant where | artichoke | thorn | hemp
  deriving DecidableEq

inductive ListKind where | blessing | vineyard
  deriving DecidableEq

def listTeacher : ListKind → Option Person
  | .blessing => some «rabbi-oshaya»
  | .vineyard => none

def listed (v : ListKind) (p : Plant) : Prop :=
  match v with
  | .blessing => p = .artichoke ∨ p = .thorn
  | .vineyard => p = .artichoke ∨ p = .hemp

theorem no_rule_from_blessing (v : ListKind) (h : listTeacher v = some «rabbi-oshaya») :
    ¬ ∃ classify : Prop → Prop, ∀ p, p ≠ .hemp →
        (classify (listed v p) ↔ listed .vineyard p) := by
  cases v <;> simp [listTeacher] at h
  rintro ⟨f,law⟩
  have yes := law .artichoke (by decide)
  have no := law .thorn (by decide)
  simp [listed] at yes no
  contradiction

/-- The unnamed view about hemp is the Sages'. Compare the result
for a collection only as the existence of a listed kind, without
assuming distance, size or rules of mutual influence. -/
inductive Hemp where | sages | exempt
  deriving DecidableEq

def hempTeacher : Hemp → Option Person
  | .sages => none
  | .exempt => some «rabbi-tarfon»

def containsKind (v : Hemp) (present : Plant → Prop) :=
  ∃ p, present p ∧ listed .vineyard p ∧ (p ≠ .hemp ∨ v = .sages)

theorem when_hemp_matters (v : Hemp) (h : hempTeacher v = some «rabbi-tarfon»)
    (grows : Plant → Prop) :
    (containsKind .sages grows ∧ ¬ containsKind v grows) ↔
      grows .hemp ∧ ¬ grows .artichoke := by
  cases v <;> simp [hempTeacher] at h
  unfold containsKind listed
  constructor
  · rintro ⟨⟨p,g,a,_⟩,no⟩
    have notArt : ¬ grows .artichoke := fun k =>
      no ⟨.artichoke,k,Or.inl rfl,Or.inl (by decide)⟩
    exact ⟨by rcases a with rfl | rfl; contradiction; assumption,notArt⟩
  · rintro ⟨g,no⟩
    refine ⟨⟨.hemp,g,Or.inr rfl,Or.inr rfl⟩,?_⟩
    rintro ⟨p,a,(rfl|rfl),k⟩
    · exact no a
    · simp at k

/-- 5:7:5. For the caper both houses accept orlah and deny seed
mixture. Use this agreement to test a proposed inference. -/
inductive School where | shammai | hillel
  deriving DecidableEq

def caper (_ : School) : Bool × Bool := (true,false)

theorem caper_insufficient :
    ¬ ∃ f : Bool × Bool → Prop, ∀ s, f (caper s) ↔ s = School.shammai := by
  rintro ⟨f,h⟩
  have a := (h .shammai).mpr rfl
  have b := (h .hillel).mp a
  contradiction

/-- 5:7:5. An accepted classification, if available, precedes
the stem/root diagnostic on the doubt-only reading. -/
inductive Growth where | stem | root
  deriving DecidableEq

inductive Reading where | unrestricted | doubtfulOnly
  deriving DecidableEq

def maxim : Reading → Option Person
  | .unrestricted => some «rabbi-hanina-b-pappa»
  | .doubtfulOnly => none

def tree (v : Reading) (known : Option Bool) (sign : Growth) :=
  match v with
  | .unrestricted => decide (sign = Growth.stem)
  | .doubtfulOnly => known.getD (decide (sign = Growth.stem))

theorem exactly_overridden (r : Reading) (h : maxim r = some «rabbi-hanina-b-pappa»)
    (known : Option Bool) (sign : Growth) :
    tree r known sign ≠ tree .doubtfulOnly known sign ↔
    known = some (decide (sign = .root)) := by
  cases r <;> simp [maxim] at h
  cases known with
  | none => cases sign <;> simp [tree]
  | some b => cases b <;> cases sign <;> simp [tree]

/-- No rule based only on the growth sign can both preserve a
settled cabbage classification and apply the maxim in doubtful cases. -/
theorem cabbage_objection (r : Reading) (h : maxim r = some «rabbi-hanina-b-pappa») :
    ¬ ∃ f : Growth → Bool, f .stem = false ∧
      ∀ s, f s = tree r none s := by
  cases r <;> simp [maxim] at h
  rintro ⟨f,cabbage,law⟩
  have c := law .stem
  simp [tree,cabbage] at c

end Talmud.VineyardKinds
