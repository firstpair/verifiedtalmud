import VerifiedTalmud.Catalog

/-!
# Shevuot 6b:8–13, Bava Batra 115b:5 and Pesachim 54a:16

MODELING: distinguish the Persian monarch from two parallel uses
of his title for scholars. No regnal number is supplied for Shapur
and no personal name is assigned to Caesar.
-/

namespace Talmud.Persia
open Catalog
set_option autoImplicit false

/-- SOURCE: Shevuot 6b:10–12. The analogy pairs a governor with
his own king. 'none' represents the unnamed Roman emperor. -/
abbrev Crown := Option Person

inductive Office where
  | ruler (realm : Crown)
  | governor (realm : Crown)
  deriving DecidableEq

open Office

def pairedAbove : Office → Office → Prop
  | ruler a, governor b => a = b
  | _, _ => False

/-- MODELING: even granting numerical ranks for both realms, no single
strict ranking can encode precisely the two links to one's own ruler. -/
theorem no_single_scale (rank : Office → Nat) :
    ¬ ∀ a b, a ∈ [some «king-shapur», none] → b ∈ [some «king-shapur», none] →
      (pairedAbove (ruler a) (governor b) ↔ rank (governor b) < rank (ruler a)) := by
  intro h
  have sp := h (some «king-shapur») (some «king-shapur») (by simp) (by simp)
  have rr := h none none (by simp) (by simp)
  have sr := h (some «king-shapur») none (by simp) (by simp)
  have rs := h none (some «king-shapur») (by simp) (by simp)
  simp [pairedAbove] at sp rr sr rs
  omega

/-- SOURCE: Rav Pappa asks Rava which ruler is greater. Rabbi Yoḥanan
is quoted for Roman currency circulating in the entire world.
MODELING: compare circulation by strict inclusion of sets of places.
The account is a textual premise, not data on ancient trade. -/
abbrev Reach := Crown → Nat → Prop

def testimony (speaker : Person) (coins : Reach) : Prop :=
  speaker = «rabbi-yochanan-b-napacha» ∧ ∀ place, coins none place

def wider (coins : Reach) (a b : Crown) : Prop :=
  (∀ place, coins b place → coins a place) ∧
    ∃ place, coins a place ∧ ¬ coins b place

theorem strict_comparison (coins : Reach)
    (h : testimony «rabbi-yochanan-b-napacha» coins) :
    wider coins none (some «king-shapur») ↔
    ∃ place, ¬ coins (some «king-shapur») place := by
  constructor
  · rintro ⟨_,p,_,hp⟩
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨fun q _ => h.2 q,p,h.2 p,hp⟩

theorem testimony_alone :
    ∃ coins, testimony «rabbi-yochanan-b-napacha» coins ∧
      ¬ wider coins none (some «king-shapur») ∧
      ¬ wider coins (some «king-shapur») none := by
  refine ⟨fun _ _ => True, ⟨rfl, fun _ => trivial⟩, ?_⟩
  simp [wider]

theorem wider_without_authority :
    (∃ coins, testimony «rabbi-yochanan-b-napacha» coins ∧
      wider coins none (some «king-shapur»)) ∧
    ¬ pairedAbove (ruler none) (governor (some «king-shapur»)) := by
  refine ⟨⟨fun realm _ => realm = none, ⟨rfl, fun _ => rfl⟩, ?_⟩, by simp [pairedAbove]⟩
  exact ⟨fun _ _ => rfl, 0, rfl, by simp⟩

/-- DISPUTE: retain both reports in each witness of the exchange
about Anah. רבה in Bava Batra, רבא in Pesachim. -/
inductive Passage where
  | bavaBatra | pesachim
  deriving DecidableEq

def colleague : Passage → Person
  | .bavaBatra => «rabbah-b-nachmani»
  | .pesachim => «rava»

def nickname (v : Passage) (speaker target : Person) : Prop :=
  (speaker = colleague v ∧ target = «shmuel-(amora)») ∨
  (speaker = «rav-pappa» ∧ target = colleague v)

theorem excludes_monarch (v : Passage) (speaker : Person) :
    ¬ nickname v speaker «king-shapur» := by
  cases v <;> simp [nickname, colleague, «king-shapur», «shmuel-(amora)»,
    «rabbah-b-nachmani», «rava»]

theorem shared_referent (target : Person) :
    ((∃ speaker, nickname .bavaBatra speaker target) ∧
      (∃ speaker, nickname .pesachim speaker target)) ↔
    target = «shmuel-(amora)» := by
  constructor
  · rintro ⟨⟨_, h⟩,⟨_, k⟩⟩
    rcases h with ⟨_,e⟩ | ⟨_,e⟩
    · exact e
    rcases k with ⟨_,f⟩ | ⟨_,f⟩
    · exact f
    exact False.elim ((by decide : colleague .bavaBatra ≠ colleague .pesachim)
      (e.symm.trans f))
  · rintro rfl
    exact ⟨⟨_,Or.inl ⟨rfl,rfl⟩⟩, ⟨_,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem pappa_readings (a b : Person)
    (ha : nickname .bavaBatra «rav-pappa» a)
    (hb : nickname .pesachim «rav-pappa» b) :
    a = «rabbah-b-nachmani» ∧ b = «rava» ∧ a ≠ b := by
  simp [nickname, colleague, «rav-pappa», «rabbah-b-nachmani», «rava»] at *
  subst a
  subst b
  decide

end Talmud.Persia
