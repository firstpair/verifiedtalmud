import VerifiedTalmud.Catalog

/-!
# Jerusalem Sheviit and Babylonian Menachot

Keep the agricultural year, the weekly day of rest and the appointed
time of the omer distinct. Menachot 72a quotes Rabbi Yishmael's
reading of Exodus 34:21 also found in Jerusalem Sheviit 1:3.
-/

namespace Talmud.Harvest
open Catalog

/-! ## Grafts before the Sabbatical year, Jerusalem Sheviit 2:4:1,5 -/

/-- SOURCE: competing outer limits for a graft to take hold.
MODELING: elapsed counts completed days without taking hold. The
separate thirty-day rule for planting is kept as its own premise. -/
inductive Window
  | three | fortnight

def attributed (p : Person) : Window → Prop
  | .three => p = «rabbi-yehudah-b-ilai»
  | .fortnight => p = «rabbi-yose-b-chalafta» ∨ p = «shimon-bar-yochai»

def days : Window → Nat
  | .three => 3
  | .fortnight => 14

def stillPossible (w : Window) (elapsed : Nat) : Prop := elapsed < days w

theorem window_gap (short long : Window)
    (a : attributed «rabbi-yehudah-b-ilai» short)
    (b : attributed «rabbi-yose-b-chalafta» long)
    (elapsed : Nat) :
    (stillPossible long elapsed ∧ ¬ stillPossible short elapsed) ↔
      3 ≤ elapsed ∧ elapsed < 14 := by
  have s : short = .three := by
    cases short
    · rfl
    · exact False.elim ((by unfold attributed; decide : ¬ attributed «rabbi-yehudah-b-ilai» .fortnight) a)
  have l : long = .fortnight := by
    cases long
    · exact False.elim ((by unfold attributed; decide : ¬ attributed «rabbi-yose-b-chalafta» .three) b)
    · rfl
  rw [s, l]
  simp [stillPossible, days]
  omega

theorem time_remaining (w : Window) (h : attributed «shimon-bar-yochai» w)
    (lead elapsed : Nat) (early : 30 ≤ lead) (possible : stillPossible w elapsed) :
    16 < lead - elapsed := by
  cases w
  · exact False.elim ((by unfold attributed; decide : ¬ attributed «shimon-bar-yochai» .three) h)
  · simp [stillPossible, days] at possible
    omega

/-! ## The scope of reaping, Jerusalem Sheviit 1:3:1,6 -/

inductive HarvestKind
  | ordinary | omer

/-- SOURCE: Rabbi Yishmael excludes the commanded omer harvest
from the comparison with optional ploughing. The Jerusalem discussion
also says the omer cannot come from Syria.
MODELING: test these two filters only. Passing them does not imply
that the offering is valid in every other respect. -/
def exception (p : Person) (k : HarvestKind) : Prop :=
  p = «rabbi-yishmael-b-elisha» ∧ k = .omer

def available (p : Person) (k : HarvestKind) (fromSyria : Bool) : Prop :=
  exception p k ∧ fromSyria = false

theorem source_still_matters (k : HarvestKind) (fromSyria : Bool) :
    (exception «rabbi-yishmael-b-elisha» k ∧
      ¬ available «rabbi-yishmael-b-elisha» k fromSyria) ↔
    k = .omer ∧ fromSyria = true := by
  cases k <;> cases fromSyria <;> simp [exception, available]

/-! ## Reaping versus offering, Menachot 72a:9–13 and 72b:3,7 -/

/-- MODELING: early means reaped before Shabbat instead of at the
appointed time. Keep the two possible referents of דוחה separate. -/
structure Timing where
  earlyValid : Prop
  reapOverrides : Prop
  offerOverrides : Prop

/-- SOURCE: the Gemara invokes Rabbi Akiva's general principle.
Here we use only its instance for advancing the omer harvest. -/
def advanceRule (p : Person) (t : Timing) : Prop :=
  p = «rabbi-akiva» ∧ (t.earlyValid → ¬ t.reapOverrides)

/-- SOURCE: Rabbi Elazar son of Rabbi Shimon accepts that the
commanded reaping itself overrides Shabbat. Keep this premise distinct
from the bare fact that reaping is a commandment. -/
def reapingArgument (p : Person) (t : Timing) : Prop :=
  p = «rabbi-elazar-b-shimon» ∧ t.reapOverrides

def attribution11 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "ר'", "אלעזר", "בר'", "שמעון", "בשיטת", "רבי", "עקיבא", "רבו", "של", "אביו", "אמרה", "דתנן", "כלל", "אמר", "ר'", "עקיבא", "כל", "מלאכה", "שאפשר", "לו", "לעשותה", "מערב", "שבת", "אינה", "דוחה", "את", "השבת"]
def attribution12 : List String := ["וסבר", "לה", "כרבי", "ישמעאל", "דאמר", "קצירת", "העומר", "מצוה", "דתנן", "רבי", "ישמעאל", "אומר", "מה", "חריש", "רשות", "אף", "קציר", "רשות", "יצא", "קציר", "העומר", "שהיא", "מצוה"]

def transmittedBy (a b c : Person) : Prop :=
  a = «rabbah-bar-bar-chanah» ∧ b = «rabbi-yochanan-b-napacha» ∧ c = «rabbi-yishmael-b-elisha» ∧
  attribution11.take 8 = ["אמר","רבה","בר","בר","חנה","אמר","רבי","יוחנן"] ∧
  (attribution12.drop 2).take 6 = ["כרבי","ישמעאל","דאמר","קצירת","העומר","מצוה"]

theorem early_invalid (t : Timing)
    (a : advanceRule «rabbi-akiva» t)
    (e : reapingArgument «rabbi-elazar-b-shimon» t) :
    transmittedBy «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha» ∧
    ¬ t.earlyValid := by
  refine ⟨by unfold transmittedBy; decide, ?_⟩
  exact fun early => a.2 early e.2

/-- SOURCE: the answer at 72b:7 reads the override as referring to
the offering. Test whether the same answer could refer to reaping. -/
def rabbi (p : Person) (t : Timing) : Prop :=
  p = «rabi» ∧ t.earlyValid ∧ t.offerOverrides

theorem distinct_acts (t : Timing) (a : advanceRule «rabbi-akiva» t)
    (h : rabbi «rabi» t) : t.offerOverrides ∧ ¬ t.reapOverrides :=
  ⟨h.2.2, a.2 h.2.1⟩

theorem offering_not_enough :
    ∃ t : Timing, advanceRule «rabbi-akiva» t ∧ rabbi «rabi» t ∧
      ¬ reapingArgument «rabbi-elazar-b-shimon» t := by
  exact ⟨⟨True, False, True⟩, ⟨rfl, fun _ h => h⟩,
    ⟨rfl, trivial, trivial⟩, fun h => h.2⟩

/-! ## Two proposed economies on Shabbat, Menachot 63b:9–10, 64a:3–6 -/

/-- DISPUTE: Rabbi Yishmael varies the barley quantity and Rabbi
Hanina, deputy high priest, varies the number of reapers. For the
Rabbis each figure is always three. MODELING: count separate annual
harvests, one per observation. The numbers are seah of raw barley and
reaper assignments, not final flour volume or unique individuals. -/
def barley (view : Option Person) (weekdays sabbaths : Nat) : Nat :=
  if view = some «rabbi-yishmael-b-elisha» then 5 * weekdays + 3 * sabbaths
  else 3 * (weekdays + sabbaths)

def reapers (view : Option Person) (weekdays sabbaths : Nat) : Nat :=
  if view = some «rabbi-hanina-segan-hakohanim» then 3 * weekdays + sabbaths
  else 3 * (weekdays + sabbaths)

/-- Compare two rules side by side, without attributing either
authority's ruling on one matter to the other. -/
theorem distinguish_rules (weekdays sabbaths : Nat) :
    (barley (some «rabbi-yishmael-b-elisha») weekdays sabbaths ≠
      barley none weekdays sabbaths ∧
     reapers (some «rabbi-hanina-segan-hakohanim») weekdays sabbaths ≠
      reapers none weekdays sabbaths) ↔
    0 < weekdays ∧ 0 < sabbaths := by
  simp [barley, reapers]
  omega

theorem recover_calendar (w s w' s' : Nat) :
    (barley (some «rabbi-yishmael-b-elisha») w s =
      barley (some «rabbi-yishmael-b-elisha») w' s' ∧
     reapers (some «rabbi-hanina-segan-hakohanim») w s =
      reapers (some «rabbi-hanina-segan-hakohanim») w' s') ↔
    w = w' ∧ s = s' := by
  simp [barley, reapers]
  omega

/-- SOURCE: two objections to Rabba's proposed identification.
MODELING: the choices are independent parameters. The counterexamples
are possible combinations, not statements of either sage's full views. -/
theorem independent_economies (n : Nat) (pos : 0 < n) :
    (barley (some «rabbi-yishmael-b-elisha») 0 n <
      barley (some «rabbi-yishmael-b-elisha») n 0 ∧
      reapers none 0 n = reapers none n 0) ∧
    (reapers (some «rabbi-hanina-segan-hakohanim») 0 n <
      reapers (some «rabbi-hanina-segan-hakohanim») n 0 ∧
      barley none 0 n = barley none n 0) := by
  simp [barley, reapers]
  omega

end Talmud.Harvest
