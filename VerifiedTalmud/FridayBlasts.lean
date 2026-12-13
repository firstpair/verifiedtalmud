import VerifiedTalmud.Catalog
/-! Shabbat 35b:4–7. Count phrases about the three final blasts in
the local witness, including the Babylonian reading before correction.
A tekia is one signal and a terua one signal regardless of pulse count.
Keep the debate on the third announcement distinct from the ending. -/
namespace Talmud.FridayBlasts
open Catalog

def ordinary : List String := ["ותוקע","ומריע","ותוקע","ושובת"]
def initial : List String := ["שתוקעין","ומריעין","ושובתין","מתוך","מריעין"]
def corrected : List String :=
  ["שתוקעין","וחוזרין","ותוקעין","ומריעין","ושובתין","מתוך","מריעין"]

inductive Signal where | plain | broken deriving DecidableEq
open Signal
-- The final phrase 'during the terua' describes the last signal.
def decode : String → Option Signal
 | "ותוקע" | "שתוקעין" | "ותוקעין" => some plain
 | "ומריע" | "ומריעין" => some broken
 | _ => none
def tailOf (words : List String) := words.filterMap decode
def complete (xs : List Signal) := 3 + xs.length = 6
def report (p : Person) (words : List String) :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧ (words = initial ∨ words = corrected)

theorem readings :
    tailOf ordinary = [plain,broken,plain] ∧ tailOf initial = [plain,broken] ∧
    tailOf corrected = [plain,plain,broken] := ⟨rfl,rfl,rfl⟩

theorem count_selects (w : List String) (h : report «rabban-shimon-b-gamliel-(ii)» w) :
    complete (tailOf w) ↔ w = corrected := by
  rcases h.2 with rfl|rfl
  · rw [readings.2.1]; unfold complete; decide
  · rw [readings.2.2]; unfold complete; decide

theorem same_inventory :
    (tailOf ordinary).Perm (tailOf corrected) ∧ tailOf ordinary ≠ tailOf corrected := by
  rw [readings.1,readings.2.2]
  exact ⟨.cons _ (.swap _ _ _),by decide⟩

theorem ending_only (w : List String) (h : report «rabban-shimon-b-gamliel-(ii)» w) :
    (tailOf w).getLast? = some broken ∧
    (tailOf w).getLast? ≠ (tailOf ordinary).getLast? := by
  rcases h.2 with rfl|rfl <;> exact ⟨rfl,by decide⟩

theorem one_missing (extra : List Signal) :
    complete (tailOf initial ++ extra) ↔ ∃ a, extra = [a] := by
  rw [readings.2.1]
  simp [complete]
  cases extra with
  | nil => simp
  | cons a t => cases t <;> simp <;> omega

inductive Job where | fields | shops | lamps | tefillin deriving DecidableEq
open Job
def teaches (p : Person) (n : Nat) (j : Job) :=
  (p = «rabbi-natan-habavli» ∨ p = «rabi») ∧
  ((n = 1 ∧ j = fields) ∨ (n = 2 ∧ j = shops) ∨
    (n = 3 ∧ ((p = «rabbi-natan-habavli» ∧ j = lamps) ∨ (p = «rabi» ∧ j = tefillin))))

theorem shared (n : Nat) (j : Job) :
    (teaches «rabbi-natan-habavli» n j ∧ teaches «rabi» n j) ↔
    (n = 1 ∧ j = fields) ∨ (n = 2 ∧ j = shops) := by
  simp [teaches,show «rabbi-natan-habavli» ≠ «rabi» by decide,show «rabi» ≠ «rabbi-natan-habavli» by decide]
  grind

def fits (teacher pupil author : Person) (n : Nat) :=
  teacher = «rav-yehudah-b-yechezkel» ∧ pupil = «rav-yitzhak-b-rav-yehudah» ∧ teaches author n lamps

theorem corrected_instruction (p : Person) (n : Nat) :
    fits «rav-yehudah-b-yechezkel» «rav-yitzhak-b-rav-yehudah» p n ↔
    p = «rabbi-natan-habavli» ∧ n = 3 := by
  simp [fits,teaches]; grind

theorem rejected : ¬ ∃ author, fits «rav-yehudah-b-yechezkel» «rav-yitzhak-b-rav-yehudah» author 2 := by
  simp [corrected_instruction]

-- Near workers wait for distant workers before entering together.
def feasible (ready : Nat → Nat) (arrival : Nat) := ∀ worker, ready worker ≤ arrival

theorem pooled (ready : Nat → Nat) (last : Nat) (h : ∀ i, ready i ≤ ready last) (t : Nat) :
    feasible ready t ↔ ready last ≤ t :=
  ⟨fun k => k last,fun k i => Nat.le_trans (h i) k⟩
end Talmud.FridayBlasts
