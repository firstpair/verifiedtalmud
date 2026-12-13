import VerifiedTalmud.Catalog

namespace Talmud.PriestTestimony
open Catalog

/- SOURCE: Jerusalem Ketubot 2:8:1–2. Distinguish the one-witness
statements, the threshold for a formal challenge, and the separate
question about subsequent demotion.
MODELING: Compare the short statements of Judah and Shimon son of the
deputy literally with Eleazar's qualification. No claim that the
shorter formulations preclude every qualification. The unqualified
tannaitic Eleazar uses the catalog identification with Eleazar ben
Shamua. For בון בר חייה we follow the English Abun bar Hiyya, catalog
אבין בר חייא. Counts are people. The rival procedural tests stay separate. -/

def challenge (reporter source : Person) (n : Nat) :=
  reporter = «rabbi-chiyya» ∧ source = «rabbi-yochanan-b-napacha» ∧ 2 ≤ n

def matchesBare (p : Person) (admit : Prop) :=
  (p = «rabbi-yehudah-b-ilai» ∧ ¬ admit) ∨
  (p = «rabbi-shimon-b-the-assistant-chief-of-priests» ∧ admit)

def qualified (interpreter : Person) (objectors : Nat) :=
  interpreter = «rabbi-elazar-b-shamua» ∧
  ¬ challenge «rabbi-chiyya» «rabbi-yochanan-b-napacha» objectors

theorem threshold (n : Nat) :
    (¬ challenge «rabbi-chiyya» «rabbi-yochanan-b-napacha» n) ↔ n = 0 ∨ n = 1 := by
  simp only [challenge, eq_self, true_and]
  omega

theorem sides (n : Nat) :
    (matchesBare «rabbi-yehudah-b-ilai» (qualified «rabbi-elazar-b-shamua» n) ↔ 2 ≤ n) ∧
    (matchesBare «rabbi-shimon-b-the-assistant-chief-of-priests»
      (qualified «rabbi-elazar-b-shamua» n) ↔ n < 2) := by
  simp [qualified, challenge, matchesBare, «rabbi-yehudah-b-ilai», «rabbi-shimon-b-the-assistant-chief-of-priests»]

theorem pivotal (n : Nat) :
    (qualified «rabbi-elazar-b-shamua» n ∧ ¬ qualified «rabbi-elazar-b-shamua» (n+1)) ↔
      n = 1 := by
  simp only [qualified, challenge, eq_self, true_and]
  omega

-- Abun's dilemma records a proposed consequence, not a ruling.
inductive Basis where | one | two deriving DecidableEq

def dilemma (asker : Person) (b : Basis) (opposed : Nat) :=
  asker = «rebbi-abun-b-rebbi-hiyya» ∧ b = .one ∧ 1 ≤ opposed

def symmetric (authority : Person) (opposed : Nat) :=
  authority = «rav-nachman-b-yaakov» ∧ 2 ≤ opposed

theorem defendedByTwo (n : Nat) :
    (symmetric «rav-nachman-b-yaakov» n ∧ ¬ dilemma «rebbi-abun-b-rebbi-hiyya» .two n)
      ↔ 2 ≤ n := by
  simp [symmetric,dilemma]

theorem proceduralGap (n : Nat) :
    (dilemma «rebbi-abun-b-rebbi-hiyya» .one n ∧
      ¬ challenge «rabbi-chiyya» «rabbi-yochanan-b-napacha» n) ↔ n = 1 := by
  simp only [dilemma,challenge,eq_self,true_and]
  omega

theorem sameCountDifferentStage (n : Nat) :
    (symmetric «rav-nachman-b-yaakov» n ↔
      challenge «rabbi-chiyya» «rabbi-yochanan-b-napacha» n) ∧
    ¬ (symmetric «rav-nachman-b-yaakov» n ↔ qualified «rabbi-elazar-b-shamua» n) := by
  simp [symmetric,challenge,qualified]
  omega

end Talmud.PriestTestimony
