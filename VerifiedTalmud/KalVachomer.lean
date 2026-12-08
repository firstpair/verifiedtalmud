import VerifiedTalmud.Damages

/-!
# Kal vachomer and dayo (Mishnah Bava Kamma 2:5; Gemara 24b-25a)

A *kal vachomer* argues from a lenient case to a stringent one: if the lenient
case carries some stringency, the stringent case certainly does.

*Dayo* limits it: "it is enough for what is derived from an inference to be
like its source" (dayo lavo min hadin lihyot kanadon).  The conclusion may not
exceed the law of the case it was learned from.

The Mishnah's dispute between Rabbi Tarfon and the Sages over a tam that gores
in the victim's domain is the classic dispute about dayo, and the Gemara
anchors the principle in the case of Miriam (Numbers 12:14).

MODELING: a kal vachomer is reduced to three numbers on a common scale of
severity.  This captures how the two opinions combine the numbers; it does not
capture the validity conditions of a kal vachomer (for instance refutation by
a *pirkha*).
-/

namespace Talmud.KalVachomer

/-- The quantitative skeleton of a kal vachomer. -/
structure Inference where
  /-- What we would rule in the target case with no kal vachomer at all. -/
  baseline : Nat
  /-- What the kal vachomer yields if nothing limits it. -/
  raw : Nat
  /-- The law in the source case, the cap that dayo imposes. -/
  source : Nat
  deriving Repr

/-- The Sages: dayo always applies. -/
def sages (k : Inference) : Nat := max k.baseline (min k.raw k.source)

/-- Dayo would leave the kal vachomer with nothing to teach. -/
def Defeated (k : Inference) : Prop := min k.raw k.source ≤ k.baseline

instance (k : Inference) : Decidable (Defeated k) := by unfold Defeated; infer_instance

/-- Rabbi Tarfon, as the Gemara explains him (BK 25a): he too accepts dayo,
since it is in the Torah, but not where applying it would defeat the kal
vachomer altogether. -/
def tarfon (k : Inference) : Nat :=
  if Defeated k then max k.baseline k.raw else min k.raw k.source

/-! ## General facts about the two rules -/

/-- Rabbi Tarfon never concludes less than the Sages. -/
theorem sages_le_tarfon (k : Inference) : sages k ≤ tarfon k := by
  simp only [sages, tarfon, Defeated]; split <;> omega

/-- The two agree whenever dayo leaves the kal vachomer some force. -/
theorem agree_when_not_defeated (k : Inference) (h : ¬ Defeated k) :
    sages k = tarfon k := by
  simp only [Defeated] at h
  simp only [sages, tarfon, Defeated]; split <;> omega

/-- For the Sages a kal vachomer never yields more than its source (or the
baseline, if that was already higher). -/
theorem sages_capped (k : Inference) : sages k ≤ max k.baseline k.source := by
  simp only [sages]; omega

/-- They disagree exactly when dayo defeats a kal vachomer that would otherwise
have taught something. -/
theorem disagree_iff (k : Inference) :
    sages k ≠ tarfon k ↔ Defeated k ∧ k.baseline < k.raw := by
  simp only [sages, tarfon, Defeated]; split <;> omega

/-! ## Miriam (Numbers 12:14; BK 25a)

"If her father had spat in her face, would she not be shamed seven days?"  All
the more so before the Divine Presence: fourteen days.  But dayo: "let her be
shut out seven days." -/

def miriam : Inference := { baseline := 0, raw := 14, source := 7 }

/-- Everyone agrees on seven days, as the verse says.  Dayo is not defeating
the kal vachomer here, because without it there would be no days at all. -/
theorem miriam_seven_days : sages miriam = 7 ∧ tarfon miriam = 7 := by decide

theorem miriam_not_defeated : ¬ Defeated miriam := by decide

/-! ## The horn in the victim's domain (Mishnah BK 2:5) -/

open Talmud.BavaKamma

/-- Rabbi Tarfon's kal vachomer, with every number read off the liability
table.

* baseline: a tam pays half damage (Exodus 21:35), with no domain specified.
* raw: tooth and foot, which are exempt in the public domain, pay full damage
  in the victim's domain; horn, which is liable even in the public domain,
  should then certainly pay full damage there.
* source: the stringency of horn is known from the public domain, where it
  pays half.

The cases named here are undisputed, so any `Opinions` gives the same numbers
(`horn_inference_independent`). -/
def hornInference (o : Opinions) : Inference :=
  { baseline := Fraction.half.severity
    raw      := (liability o ⟨.shen, .victim, .vessels, .death⟩).severity
    source   := (liability o ⟨.keren .tam, .publicDomain, .vessels, .death⟩).severity }

theorem horn_inference_independent (o o' : Opinions) : hornInference o = hornInference o' := by
  simp [hornInference, liability]

/-- The premise: in the public domain tooth is treated more leniently than
horn. -/
theorem horn_premise (o : Opinions) :
    liability o ⟨.shen, .publicDomain, .vessels, .death⟩
      < liability o ⟨.keren .tam, .publicDomain, .vessels, .death⟩ := by
  simp [liability]; decide

/-- Here dayo does defeat the kal vachomer: capped at half, it teaches nothing
beyond what the verse already said. -/
theorem horn_defeated (o : Opinions) : Defeated (hornInference o) := by
  simp [hornInference, liability, Defeated, Fraction.severity]

/-- The Sages conclude half damage. -/
theorem horn_sages (o : Opinions) : sages (hornInference o) = Fraction.half.severity := by
  simp [hornInference, liability, sages, Fraction.severity]

/-- Rabbi Tarfon concludes full damage. -/
theorem horn_tarfon (o : Opinions) : tarfon (hornInference o) = Fraction.full.severity := by
  simp [hornInference, liability, tarfon, Defeated, Fraction.severity]

/-- Rabbi Tarfon's second attempt in the Mishnah: "I will not derive horn from
horn; I will derive horn from foot."  He reorders the argument so that the
source appears to be foot in the victim's domain (full damage).  The Sages
answer dayo again: however the argument is arranged, the stringency of horn
over foot is only known from the public domain, where horn pays half.  In this
model the reordering does not change `source`, so the Sages' answer stands. -/
theorem second_attempt_same_result (o : Opinions) :
    sages { hornInference o with
            raw := (liability o ⟨.regel, .victim, .vessels, .death⟩).severity }
      = Fraction.half.severity := by
  simp [hornInference, liability, sages, Fraction.severity]

/-- The link between the two files: the entry for a tam's horn in the victim's
domain in the liability table is exactly what each side's treatment of dayo
derives. -/
theorem table_matches_derivation (o : Opinions) (v : Victim) (h : Harm) :
    (liability o ⟨.keren .tam, .victim, v, h⟩).severity =
      match o.kerenInVictimDomain with
      | .tarfon => tarfon (hornInference o)
      | .sages  => sages (hornInference o) := by
  cases hk : o.kerenInVictimDomain <;>
    simp [hornInference, liability, sages, tarfon, Defeated, Fraction.severity, hk]

end Talmud.KalVachomer
