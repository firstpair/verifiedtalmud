import VerifiedTalmud.Catalog

namespace Talmud.SaltedTerms
open Catalog

/- SOURCE: Jerusalem Nedarim 6:3:1–4. Distinguish the ordinary word
for salted fish from a vow covering all salted things, the olive
argument, and Shimon ben Eleazar's singular and plural fish terms.
MODELING: Contrast a preservation test with one admitting salt at
the moment of eating. For weights the passage about a litra supplies
a strict smallness cutoff. Using its complement as the large class
is the explicit two-class reading here. No species is inferred from
weight and no local vocabulary is imposed on other regions. -/

structure Portion where
  fish : Prop
  preserved : Prop
  dipped : Prop

def salted (briefCounts : Bool) (p : Portion) :=
  p.preserved ∨ (briefCounts = true ∧ p.dipped)

def narrow (briefCounts : Bool) (p : Portion) := p.fish ∧ salted briefCounts p

def oliveProfile (reporter : Person) (p : Portion) :=
  reporter = «rebbi-hiyya-b-zabda» ∧ ¬ p.fish ∧ p.dipped ∧ ¬ p.preserved

theorem discriminatingFood (p : Portion) :
    (salted true p ∧ ¬ salted false p ∧ ¬ narrow true p) ↔
      oliveProfile «rebbi-hiyya-b-zabda» p := by
  unfold salted narrow oliveProfile
  simp [salted]
  grind

theorem olive (p : Portion) (h : oliveProfile «rebbi-hiyya-b-zabda» p) (b : Bool) :
    (salted b p ↔ b = true) ∧ ¬ narrow b p := by
  obtain ⟨_,hf,hd,hp⟩ := h
  simp [narrow,salted,hp,hf,hd]

inductive Word where | dag | dagim | dagah deriving DecidableEq

def bans (p : Person) (w : Word) (large sardine : Prop) :=
  p = «rabbi-shimon-b-elazar» ∧
  ((w = .dag ∧ large) ∨ w = .dagim ∨ (w = .dagah ∧ sardine))

def small (via : Person) (unit weight : Nat) :=
  via = «rav-zera» ∧ weight < unit

theorem singularPlural (u w : Nat) (s : Prop) :
    (bans «rabbi-shimon-b-elazar» .dagim (u ≤ w) s ∧
      ¬ bans «rabbi-shimon-b-elazar» .dag (u ≤ w) s) ↔ small «rav-zera» u w := by
  simp [small,bans]

theorem thresholdWitness (u : Nat) (positive : 0 < u) (s : Prop) :
    small «rav-zera» u (u-1) ∧
      ¬ bans «rabbi-shimon-b-elazar» .dag (u ≤ u-1) s ∧
      bans «rabbi-shimon-b-elazar» .dag (u ≤ u) s := by
  simp only [small,bans]
  grind

theorem complementary (l s : Prop) :
    (bans «rabbi-shimon-b-elazar» .dag l s ↔
      ¬ bans «rabbi-shimon-b-elazar» .dagah l s) ↔ (s ↔ ¬ l) := by
  simp [bans]
  grind

-- Under an explicit customary-usage criterion the contrast with
-- a small fish tests exactly the proposed scope of the noun.
def localRule (speaker : Person) (soldAsFish : Prop) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ soldAsFish

theorem customaryAgreement (localUse large sardine : Prop) :
    (localRule «rabbi-yochanan-b-napacha» localUse ↔
      bans «rabbi-shimon-b-elazar» .dag large sardine) ↔ (localUse ↔ large) := by
  simp [localRule,bans]

end Talmud.SaltedTerms
