import VerifiedTalmud.Catalog

/-!
# Doubt about a previous recitation

Jerusalem Talmud Berakhot 1:1:4 and Bavli Berakhot 21a:7,13.
Only uncertainty about having already performed the act is modeled.
Remembering during prayer that one already prayed (21a:14) is a different case.

SOURCE: The Venice text reads Rav Yirmeyah. Following Guggenheimer, note 13,
we index him as Rav Yirmeyah bar Abba, distinct from Rabbi Yirmeyah. Zeira
reports his view. The concluding Shema inference has no new named speaker.
-/

namespace Talmud.Doubt
open Catalog

inductive Work | jerusalem | bavli
  deriving DecidableEq

inductive Voice
  | report (transmitter authority : Person)
  | direct (speaker : Person)
  | inference
  deriving DecidableEq

inductive Act | grace | amidah | shema | emetVeyatziv
  deriving DecidableEq

inductive Wording
  | repeat | doNotPray | doesNotRepeat | wish | unaddressed
  deriving DecidableEq

/-- DISPUTE: record the different wordings before interpreting their force.
The Jerusalem Shema argument appeals to a reading before the proper time.
In Bavli 21a:13 we group the adjacent Shema and prayer clauses under Elazar,
following Goldschmidt. The second clause does not repeat his name. -/
def wording (w : Work) (v : Voice) (a : Act) : Wording :=
  if v = .direct «rabbi-yochanan-b-napacha» ∧ a = .amidah then .wish
  else match w with
  | .jerusalem =>
    if v = .report «rav-zera» «rav-yirmeyah-b-abba» then
      match a with
      | .grace => .repeat
      | .amidah => .doNotPray
      | _ => .unaddressed
    else if v = .inference ∧ a = .shema then .repeat else .unaddressed
  | .bavli =>
    if v = .direct «rav-yehudah-b-yechezkel» then
      match a with
      | .shema => .doesNotRepeat
      | .emetVeyatziv => .repeat
      | _ => .unaddressed
    else if v = .direct «rabbi-elazar-b-pedat» then
      match a with
      | .shema => .repeat
      | .amidah => .doesNotRepeat
      | _ => .unaddressed
    else .unaddressed

inductive Judgment | obligatory | voluntary | forbidden
  deriving DecidableEq

/-- MODELING: possible readings. Permission includes obligatory action.
Read Yohanan's wish minimally as allowing prayer. It does not by itself
settle whether repetition is required. Read the Bavli negative minimally
as removing the duty, following Goldschmidt. An unaddressed case imposes
no constraint. None of these conventions resolves the practical law. -/
def fits : Wording → Judgment → Prop
  | .repeat, j => j = .obligatory
  | .doNotPray, j => j = .forbidden
  | .doesNotRepeat, j => j ≠ .obligatory
  | .wish, j => j ≠ .forbidden
  | .unaddressed, _ => True

theorem zeira_contrast (j : Judgment) :
    let v := Voice.report «rav-zera» «rav-yirmeyah-b-abba»
    (fits (wording .jerusalem v .grace) j ↔ j = .obligatory) ∧
    (fits (wording .jerusalem v .amidah) j ↔ j = .forbidden) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem jerusalem_prayer_conflict (j : Judgment) :
    fits (wording .jerusalem (.report «rav-zera» «rav-yirmeyah-b-abba») .amidah) j ↔
    ¬ fits (wording .jerusalem (.direct «rabbi-yochanan-b-napacha») .amidah) j := by
  change j = .forbidden ↔ ¬ j ≠ .forbidden
  exact ⟨fun h hn => hn h, fun h => Decidable.byContradiction h⟩

theorem yohanan_open_duty (w : Work) :
    let text := wording w (.direct «rabbi-yochanan-b-napacha») .amidah
    fits text .voluntary ∧ fits text .obligatory ∧ ¬ fits text .forbidden :=
  ⟨by intro h; contradiction, by intro h; contradiction, fun h => h rfl⟩

theorem shema_inference_separate :
    wording .jerusalem .inference .shema = .repeat ∧
    wording .jerusalem (.report «rav-zera» «rav-yirmeyah-b-abba») .shema =
      .unaddressed :=
  ⟨rfl, rfl⟩

theorem rav_yehuda_contrast (j : Judgment) :
    let v := Voice.direct «rav-yehudah-b-yechezkel»
    fits (wording .bavli v .shema) j ↔ ¬ fits (wording .bavli v .emetVeyatziv) j :=
  Iff.rfl

/-- A genuine conflict requires that no single reading fits both reports.
Silence on either side cannot produce one. -/
theorem shema_dispute (a : Act) :
    (¬ ∃ j, fits (wording .bavli (.direct «rav-yehudah-b-yechezkel») a) j ∧
      fits (wording .bavli (.direct «rabbi-elazar-b-pedat») a) j) ↔
      a = .shema := by
  cases a with
  | grace => exact iff_of_false (fun h => h ⟨.voluntary, trivial, trivial⟩) (by decide)
  | amidah => exact iff_of_false (fun h => h ⟨.voluntary, trivial, by intro h; contradiction⟩) (by decide)
  | shema => exact ⟨fun _ => rfl, fun _ ⟨_, hn, h⟩ => hn h⟩
  | emetVeyatziv => exact iff_of_false (fun h => h ⟨.obligatory, rfl, trivial⟩) (by decide)

theorem shared_shema_conclusion (j : Judgment) :
    fits (wording .jerusalem .inference .shema) j ↔
    fits (wording .bavli (.direct «rabbi-elazar-b-pedat») .shema) j :=
  Iff.rfl

/-- A possible common reading of two minimal constraints. This does not
establish that the speakers intended to agree. -/
theorem bavli_common_reading (j : Judgment) :
    (fits (wording .bavli (.direct «rabbi-elazar-b-pedat») .amidah) j ∧
      fits (wording .bavli (.direct «rabbi-yochanan-b-napacha») .amidah) j) ↔
      j = .voluntary := by
  change (j ≠ .obligatory ∧ j ≠ .forbidden) ↔ j = .voluntary
  cases j <;> decide

end Talmud.Doubt
