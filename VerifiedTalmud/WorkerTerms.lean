import VerifiedTalmud.Catalog

/-!
# Work, produce and custody

SOURCE: Jerusalem Talmud Bava Metzia 6:4:1–2 (Venice). Sumkhos
reports Rabbi Meir's excess-volume thresholds. We use the baraita's
four fixed cases. A ship depends on size and is excluded.

MODELING: Additional whole qab above the agreed amount, six per se'ah.
At the stated increment the numerical threshold is met. No inference
about causation or a damages award. Split-load questions test only the
numerical rule for each job separately.

SOURCE: 7:4:1–2. Rabbi Elazar Hisma caps eating by the worker's wage.
Elazar ben Antigonos reports Elazar son of Rabbi Yannai reading the
example as permitting consumption above wages. An alternative report
by Rabbi Yohanan from Rabbi Yannai mentions the first and last bunch.

MODELING: Treat the reports as affirmative examples, with other
conditions satisfied. Neither report restricts permission to its own
examples. We test only the wage cap, not the Sages' separate advice.

SOURCE: 7:7:1. Compare one and two wolves and the two-dog case. Use
the ordinary paid keeper with no contractual variation. The conclusions
concern the category of unavoidable accident alone.
-/

namespace Talmud.WorkerTerms
open Catalog

inductive Carrier where
  | porter | donkey | camel | cart
  deriving DecidableEq

def limit : Carrier → Nat
  | .porter => 1
  | .donkey => 3
  | .camel => 6
  | .cart => 18

def meets (speaker source : Person) (c : Carrier) (extra : Nat) :=
  speaker = sumkhos ∧ source = «rabbi-meir» ∧ limit c ≤ extra

theorem all_carriers (x : Nat) :
    (∀ c, meets sumkhos «rabbi-meir» c x) ↔ 18 ≤ x := by
  constructor
  · intro h
    exact (h .cart).2.2
  · intro h c
    cases c <;> simp [meets,limit] <;> omega

theorem different_limits (a b : Carrier) (x : Nat) :
    (meets sumkhos «rabbi-meir» a x ∧ ¬ meets sumkhos «rabbi-meir» b x) ↔
    limit a ≤ x ∧ x < limit b := by
  simp [meets]

theorem threshold_identifies (a b : Carrier) :
    (∀ x, meets sumkhos «rabbi-meir» a x ↔ meets sumkhos «rabbi-meir» b x) ↔ a = b := by
  constructor
  · intro h
    have p := (h (limit a)).mp ⟨rfl,rfl,Nat.le_refl _⟩
    have q := (h (limit b)).mpr ⟨rfl,rfl,Nat.le_refl _⟩
    cases a <;> cases b <;> simp [meets,limit] at *
  · rintro rfl x
    exact Iff.rfl

theorem split_excess (c : Carrier) (n : Nat) :
    (∃ x y, x + y = n ∧ ¬ meets sumkhos «rabbi-meir» c x ∧
      ¬ meets sumkhos «rabbi-meir» c y) ↔ n + 2 ≤ 2 * limit c := by
  simp only [meets]
  constructor
  · rintro ⟨x,y,h,u,v⟩
    simp at u v
    omega
  · intro h
    refine ⟨min n (limit c - 1), n - min n (limit c - 1), ?_⟩
    simp
    omega

theorem same_total (c : Carrier) :
    (∃ x y, meets sumkhos «rabbi-meir» c (x+y) ∧
      ¬ meets sumkhos «rabbi-meir» c x ∧ ¬ meets sumkhos «rabbi-meir» c y) ↔
    c ≠ .porter := by
  cases c <;> simp [meets,limit]
  all_goals
    first
    | exact ⟨1,2,by decide⟩
    | exact ⟨1,5,by decide⟩
    | exact ⟨1,17,by decide⟩
    | grind

def capped (teacher : Person) (wage food : Nat) :=
  teacher = «rabbi-elazar-hisma» ∧ food ≤ wage

def aboveExample (speaker source : Person) (wage food : Nat) :=
  speaker = «rebbi-eleazar-b-antigonos» ∧ source = «rebbi-eleazar-b-rebbi-yannai» ∧
  wage < food

theorem denar_example (wage denar : Nat) :
    (aboveExample «rebbi-eleazar-b-antigonos» «rebbi-eleazar-b-rebbi-yannai» wage denar ∧
     ¬ capped «rabbi-elazar-hisma» wage denar) ↔ wage < denar := by
  simp [aboveExample, capped]

theorem two_portions (w n : Nat) :
    (∃ x y, x+y = n ∧ capped «rabbi-elazar-hisma» w x ∧ capped «rabbi-elazar-hisma» w y ∧
     aboveExample «rebbi-eleazar-b-antigonos» «rebbi-eleazar-b-rebbi-yannai» w n) ↔
    w < n ∧ n ≤ 2*w := by
  simp [capped, aboveExample]
  constructor
  · rintro ⟨x,y,h⟩
    omega
  · intro h
    exact ⟨w,n-w,by omega⟩

def edge (speaker source : Person) (first last price : Nat) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ source = «rabbi-yannai» ∧
  (price = first ∨ price = last)

theorem both_edges (f l w : Nat) :
    (∀ p, edge «rabbi-yochanan-b-napacha» «rabbi-yannai» f l p →
          capped «rabbi-elazar-hisma» w p) ↔ max f l ≤ w := by
  constructor
  · intro h
    have a := (h f ⟨rfl,rfl,Or.inl rfl⟩).2
    have b := (h l ⟨rfl,rfl,Or.inr rfl⟩).2
    omega
  · intro h p hp
    unfold edge at hp
    exact ⟨rfl,by omega⟩

theorem one_edge_above (f l w : Nat) :
    (∃ x y, edge «rabbi-yochanan-b-napacha» «rabbi-yannai» f l x ∧
      edge «rabbi-yochanan-b-napacha» «rabbi-yannai» f l y ∧
      aboveExample «rebbi-eleazar-b-antigonos» «rebbi-eleazar-b-rebbi-yannai» w x ∧ y ≤ w) ↔
    min f l ≤ w ∧ w < max f l := by
  simp [edge,aboveExample]
  omega

def wolves (p : Person) (pair season : Prop) :=
  pair ∨ (p = «rabbi-yehudah-b-ilai» ∧ season)

def twoDogs (speaker source : Person) (different : Prop) :=
  speaker = «yaddua-the-babylonian» ∧ source = «rabbi-meir» ∧ different

theorem wolf_exception (pair season : Prop) :
    (wolves «rabbi-yehudah-b-ilai» pair season ∧ ¬ pair) ↔ season ∧ ¬ pair := by
  simp [wolves]
  grind

theorem headcount_insufficient :
    ¬ ∃ f : Nat → Prop, ∀ directions : Prop,
      (f 2 ↔ twoDogs «yaddua-the-babylonian» «rabbi-meir» directions) := by
  rintro ⟨f,h⟩
  exact ((h False).mp ((h True).mpr ⟨rfl,rfl,trivial⟩)).2.2

end Talmud.WorkerTerms
