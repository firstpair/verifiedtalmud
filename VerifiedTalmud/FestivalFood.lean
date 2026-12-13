import VerifiedTalmud.Catalog

/-!
# Festival measures

SOURCE: Beitzah 29a:2–10. For "fill this vessel" without a specified
amount, Shmuel (via Rav Yehuda) and Rava draw different distinctions
between measuring vessels in interpreting the Sages and Rabbi Yehuda.
The earlier case of a balance with a makeshift weight goes the other way.

MODELING: Separate the interpreter from the position interpreted.
Do not infer what Shmuel would say about naming a unit in the request.

SOURCE: Jerusalem Talmud Beitzah 3:8:1–3, Venice. Follow Guggenheimer
in reading Rav Huna's "less or more" against Rabbi Elazar's exact fill
with measurement tomorrow. We use the conventional amoraic entry for
unqualified Elazar. The short statement supplies no patronymic.

MODELING: Compare a particular exact-fill request with measuring
postponed. Partial and excess amounts are relative to a target measure.
No general permission is inferred from the example. Compare advance
filling by Abba Shaul ben Botnit with the arithmetic of retained drops.
This is an accounting model, not a finding of liability.
-/

namespace Talmud.FestivalFood
open Catalog

inductive Vessel where
  | ordinary | prospective | dedicated
  deriving DecidableEq

def sages (reader : Person) (v : Vessel) : Prop :=
  (reader = «shmuel-(amora)» ∧ v ≠ .dedicated) ∨ reader = rava

def dissent (reader teacher : Person) (v : Vessel) : Prop :=
  teacher = «rabbi-yehudah-b-ilai» ∧
  ((reader = «shmuel-(amora)» ∧ v = .ordinary) ∨
   (reader = rava ∧ v ≠ .dedicated))

theorem shmuel_divide (v : Vessel) :
    (sages «shmuel-(amora)» v ∧
     ¬ dissent «shmuel-(amora)» «rabbi-yehudah-b-ilai» v) ↔ v = .prospective := by
  cases v <;> simp [sages, dissent, «shmuel-(amora)», rava]

theorem rava_divide (v : Vessel) :
    (sages rava v ∧ ¬ dissent rava «rabbi-yehudah-b-ilai» v) ↔ v = .dedicated := by
  cases v <;> simp [sages, dissent, «shmuel-(amora)», rava]

theorem shared_boundary (v : Vessel) :
    sages «shmuel-(amora)» v ↔ dissent rava «rabbi-yehudah-b-ilai» v := by
  cases v <;> simp [sages, dissent, «shmuel-(amora)», rava]

theorem reader_independent (v : Vessel) :
    ((sages «shmuel-(amora)» v ↔ sages rava v) ∧
      (dissent «shmuel-(amora)» «rabbi-yehudah-b-ilai» v ↔
       dissent rava «rabbi-yehudah-b-ilai» v)) ↔ v = .ordinary := by
  cases v <;> simp [sages, dissent, «shmuel-(amora)», rava]

inductive Act where
  | fill (v : Vessel)
  | balance

def majorityAct (reader : Person) : Act → Prop
  | .fill v => sages reader v
  | .balance => False

def minorityAct (reader teacher : Person) : Act → Prop
  | .fill v => dissent reader teacher v
  | .balance => teacher = «rabbi-yehudah-b-ilai»

theorem no_uniform_order (reader : Person) (hr : reader = «shmuel-(amora)» ∨ reader = rava) :
    (∃ a, majorityAct reader a ∧ ¬ minorityAct reader «rabbi-yehudah-b-ilai» a) ∧
    (∃ b, minorityAct reader «rabbi-yehudah-b-ilai» b ∧ ¬ majorityAct reader b) := by
  refine ⟨?_, .balance, rfl, id⟩
  rcases hr with rfl | rfl
  · exact ⟨.fill .prospective, (shmuel_divide _).mpr rfl⟩
  · exact ⟨.fill .dedicated, (rava_divide _).mpr rfl⟩

def deviation (teacher : Person) (target actual : Nat) : Prop :=
  teacher = «rav-huna» ∧ (actual < target ∨ target < actual)

def exactRequest (teacher : Person) (target actual : Nat) (later : Prop) : Prop :=
  teacher = «rabbi-elazar-b-pedat» ∧ actual = target ∧ later

theorem postponement (target actual : Nat) (later : Prop) :
    exactRequest «rabbi-elazar-b-pedat» target actual later ↔
      later ∧ ¬ deviation «rav-huna» target actual := by
  simp [exactRequest, deviation]
  grind

theorem two_fills (target x y : Nat) (h : x + y = 2 * target) :
    (deviation «rav-huna» target x ∧ deviation «rav-huna» target y) ↔
    (x < target ∧ target < y) ∨ (y < target ∧ target < x) := by
  simp [deviation]
  omega

theorem aggregate_insufficient (target : Nat) (hp : 1 < target) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y = target + target ∧
      deviation «rav-huna» target x ∧ deviation «rav-huna» target y ∧
      exactRequest «rabbi-elazar-b-pedat» target target True := by
  exact ⟨target - 1, target + 1, by simp [deviation, exactRequest]; omega⟩

/-- A single accounting line. Pre-filled vessels go directly to the
customer. In the comparison case a transfer leaves some liquid behind. -/
def advance (grocer : Person) (credited delivered : Nat) : Prop :=
  grocer = «abba-shaul-b-botnit» ∧ credited = delivered

theorem retained_difference (credit direct transferred drops : Nat)
    (ha : advance «abba-shaul-b-botnit» credit direct)
    (ht : transferred + drops = credit) :
    direct - transferred = drops ∧ (transferred < direct ↔ 0 < drops) := by
  unfold advance at ha
  omega

theorem batch_shortfall (credit direct transferred drops count : Nat)
    (ha : advance «abba-shaul-b-botnit» credit direct)
    (ht : transferred + drops = credit) :
    count * transferred + count * drops = count * direct := by
  rw [← Nat.mul_add, ht, ha.2]

end Talmud.FestivalFood
