import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Chagigah 2:7 and 3:4–7

MODELING: keep distinct the standard of ritual purity, the object
covered by a statement, and the period when it can be relied on.
Comparisons of witnesses concern the supplied texts only.
-/

namespace Talmud.FestivalTrust
open Catalog
set_option autoImplicit false

/-- SOURCE: 2:7:1. Each named example records a particular achievement
and a particular higher standard at which the cloth is treated as
midras. Nothing here asserts that an unmentioned garment was pure. -/
inductive Standard where
  | sancta | ashes
  deriving DecidableEq

def exampleOf (p : Person) (s : Standard) : Prop :=
  (p = «yose-b-yoezer» ∧ s = .sancta) ∨
  (p = «rabbi-yohanan-b-gudgada» ∧ s = .ashes)

/-- Two explicit qualifications are kept distinct. -/
def priestlyPiety (p : Person) : Prop := p = «yose-b-yoezer»
def lifelongSancta (p : Person) : Prop := p = «rabbi-yohanan-b-gudgada»

theorem distinction_not_immunity :
    (priestlyPiety «yose-b-yoezer» ∧
      ¬ ∀ p, priestlyPiety p → ¬ exampleOf p .sancta) ∧
    (lifelongSancta «rabbi-yohanan-b-gudgada» ∧
      ¬ ∀ p, lifelongSancta p → ¬ exampleOf p .ashes) := by
  exact ⟨⟨rfl, fun h => h _ rfl (Or.inl ⟨rfl,rfl⟩)⟩,
    ⟨rfl, fun h => h _ rfl (Or.inr ⟨rfl,rfl⟩)⟩⟩

/-- SOURCE: 3:4:1. The supplied Hebrew has שבעים, the English
translation "sixty". These are readings, not two named rulings. -/
inductive Text where
  | hebrew | english

def earlyBarrels (text : Text) (daysBeforePress : Nat) : Prop :=
  0 < daysBeforePress ∧ daysBeforePress ≤ (match text with
    | .hebrew => 70
    | .english => 60)

theorem witness_gap (days : Nat) :
    (earlyBarrels .hebrew days ∧ ¬ earlyBarrels .english days) ↔
      61 ≤ days ∧ days ≤ 70 := by
  simp [earlyBarrels]
  omega

/-- SOURCE: 3:4:2 distinguishes the wine from its container.
3:5:3 treats a small earthen pot of water in the specified zone
inside Modiin. The two scenarios are distinct. -/
structure Evidence where
  vessel : Bool
  liquid : Bool
  deriving DecidableEq

def judeanWine : Evidence := ⟨false,true⟩
def water (sage : Person) (e : Evidence) : Prop :=
  (sage = «rabbi-shimon-b-lakish» ∧ e = ⟨true,false⟩) ∨
  (sage = «rabbi-yochanan-b-napacha» ∧ e = ⟨true,true⟩)

theorem neither_direction (e : Evidence) (h : water «rabbi-shimon-b-lakish» e) :
    (e.vessel = true ∧ e.liquid = false) ∧
    (judeanWine.liquid = true ∧ judeanWine.vessel = false) := by
  simp [water, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»] at h
  subst e
  decide

theorem water_requires_separate_question (a b : Evidence)
    (ha : water «rabbi-shimon-b-lakish» a)
    (hb : water «rabbi-yochanan-b-napacha» b) :
    a.vessel = b.vessel ∧ ¬ ∃ f : Bool → Bool,
      f a.vessel = a.liquid ∧ f b.vessel = b.liquid := by
  simp [water, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»] at ha hb
  subst a
  subst b
  simp

/-- SOURCE: 3:4:8–9. In both cases read the two clauses of Rabbi
Akiva's objection literally. The second is the contrapositive of
the first. Rabbi Yoḥanan supplies the stringent resolution. -/
def challenge (sage : Person) (own others : Bool) : Prop :=
  sage = «rabbi-akiva» ∧ (own = true → others = true) ∧
    (others = false → own = false)

def stringent (sage : Person) (own others : Bool) : Prop :=
  sage = «rabbi-yochanan-b-napacha» ∧ own = false ∧ others = false

theorem reverse_clause (own others : Bool) :
    challenge «rabbi-akiva» own others ↔ ¬ (own = true ∧ others = false) := by
  cases own <;> cases others <;> simp [challenge]

theorem strict_requires_premise (own others : Bool) :
    stringent «rabbi-yochanan-b-napacha» own others ↔
    challenge «rabbi-akiva» own others ∧ others = false := by
  cases own <;> cases others <;> simp [challenge,stringent]

theorem challenge_underdetermines :
    ∃ own others, challenge «rabbi-akiva» own others ∧
      ¬ stringent «rabbi-yochanan-b-napacha» own others := by
  exact ⟨true,true,by unfold challenge stringent; decide⟩

/-- SOURCE: 3:7:1–3. Use the Hebrew רבי יונתן in the report
from Rabbi Shmuel bar Naḥman. Only barrels opened during the
festival are compared. No position about dough follows here. -/
inductive Contents where
  | wine | oil
  deriving DecidableEq

def mayFinish (via source : Person) (view : Option Person) (c : Contents) : Prop :=
  via = «rabbi-shmuel-b-nahmani» ∧ source = «rabbi-yonatan» ∧
  c = .wine ∧ view = some «rabbi-yehudah-b-ilai»

theorem barrel_dispute (c : Contents) :
    (mayFinish «rabbi-shmuel-b-nahmani» «rabbi-yonatan» (some «rabbi-yehudah-b-ilai») c ∧
     ¬ mayFinish «rabbi-shmuel-b-nahmani» «rabbi-yonatan» none c) ↔ c = .wine := by
  simp [mayFinish]

/-- MODELING: 3:7:2 gives a reason for permission to finish. Assume
a seller will open if all will sell now, or if sale of any surplus
may continue afterwards. Ignore other incentives. -/
def opens (view : Option Person) (c : Contents) (stock demand : Nat) : Prop :=
  stock ≤ demand ∨ mayFinish «rabbi-shmuel-b-nahmani» «rabbi-yonatan» view c

theorem incentive (c : Contents) (stock demand : Nat) :
    (opens (some «rabbi-yehudah-b-ilai») c stock demand ∧ ¬ opens none c stock demand) ↔
      c = .wine ∧ demand < stock := by
  simp [opens,mayFinish]
  grind

end Talmud.FestivalTrust
