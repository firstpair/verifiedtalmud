import VerifiedTalmud.Catalog

/-!
# Court appraisals, agents and procedures

SOURCE: Ketubot 99b:16–18, 100a:1–3, 100b:2–4. Rav Sheshet's
limit on Rabban Shimon ben Gamliel's rule is illustrated by 100 for
200 and the reverse. Use the conventional second patriarch here.

MODELING: Interpolate an inclusive factor of two from those examples,
with positive values and no independent procedural defect. Compare
the Sages only at their stated one-sixth error relative to market value.
The agent comparison formalizes two analogies, not their monetary impact.

SOURCE: Ketubot 100a:9–12 distinguishes a decision later reversed from
a decision only contemplated. At 100b:4–14 the text offers alternative
contexts where no announcement was required. Keep those alternatives
separate. At 100b:15–16 the text reconciles immediate and market sales.

MODELING: Test only a single procedural ground for reversal. The market
model uses an illustrative inclusive delay threshold, not a number of
days supplied in the source. Single-name Avimi is indexed as written.
-/

namespace Talmud.CourtAppraisal
open Catalog

def withinLimit (transmitter reporter teacher : Person) (v p : Nat) :=
  transmitter = «rav-huna-bar-yehuda» ∧ reporter = «rav-sheshet» ∧ teacher = «rabban-shimon-b-gamliel-(ii)» ∧
    0 < v ∧ v ≤ 2*p ∧ p ≤ 2*v

theorem symmetric (v p : Nat) :
    withinLimit «rav-huna-bar-yehuda» «rav-sheshet» «rabban-shimon-b-gamliel-(ii)» v p ↔
    withinLimit «rav-huna-bar-yehuda» «rav-sheshet» «rabban-shimon-b-gamliel-(ii)» p v := by
  simp [withinLimit]
  omega

theorem exact_sixth (v p : Nat) (positive : 0 < v)
    (error : 6 * (v-p) = v ∨ 6 * (p-v) = v) :
    withinLimit «rav-huna-bar-yehuda» «rav-sheshet» «rabban-shimon-b-gamliel-(ii)» v p ∧
      v < 2*p ∧ p < 2*v := by
  simp [withinLimit]
  omega

theorem lower_edge (v p : Nat) (hv : 0 < v) :
    (withinLimit «rav-huna-bar-yehuda» «rav-sheshet» «rabban-shimon-b-gamliel-(ii)» v p ∧
      ¬ withinLimit «rav-huna-bar-yehuda» «rav-sheshet» «rabban-shimon-b-gamliel-(ii)» v (p-1)) ↔
      p = (v+1)/2 := by
  simp [withinLimit]
  omega

theorem upper_edge (v p : Nat) (hv : 0 < v) :
    (withinLimit «rav-huna-bar-yehuda» «rav-sheshet» «rabban-shimon-b-gamliel-(ii)» v p ∧
      ¬ withinLimit «rav-huna-bar-yehuda» «rav-sheshet» «rabban-shimon-b-gamliel-(ii)» v (p+1)) ↔
      p = 2*v := by
  simp [withinLimit]
  omega

def courtLike (reporter source : Person) (benefits actsAlone : Prop) :=
  source = «rav-nachman-b-yaakov» ∧
  ((reporter = rava ∧ ¬ benefits) ∨ (reporter = «rav-shmuel-b-bisna» ∧ ¬ actsAlone))

theorem agent_profile (own lone : Prop) :
    (courtLike rava «rav-nachman-b-yaakov» own lone ∧
      ¬ courtLike «rav-shmuel-b-bisna» «rav-nachman-b-yaakov» own lone) ↔
    ¬ own ∧ lone := by
  simp [courtLike,rava,«rav-shmuel-b-bisna»]

theorem analogies_agree (own lone : Prop) :
    (courtLike rava «rav-nachman-b-yaakov» own lone ↔
      courtLike «rav-shmuel-b-bisna» «rav-nachman-b-yaakov» own lone) ↔
    (own ↔ lone) := by
  simp [courtLike,rava,«rav-shmuel-b-bisna»]
  grind

def history (teacher judge objector : Person) (issued revoked : Prop) :=
  judge = rabi ∧ objector = «perata-son-of-rabbi-elazar» ∧ ((teacher = «rav-dimi» ∧ issued ∧ revoked) ∨
   (teacher = «rav-safra» ∧ ¬ issued ∧ ¬ revoked))

theorem final_outcome (i r j s : Prop)
    (a : history «rav-dimi» rabi «perata-son-of-rabbi-elazar» i r) (b : history «rav-safra» rabi «perata-son-of-rabbi-elazar» j s) :
    ((i ∧ ¬ r) ↔ (j ∧ ¬ s)) ∧ ¬ (i ↔ j) := by
  simp [history, «rav-dimi», «rav-safra»] at a b
  grind

theorem shared_principle (p : Person) (i r : Prop) (h : history p rabi «perata-son-of-rabbi-elazar» i r) :
    (i → r) ∧ ¬ (i ∧ ¬ r) := by
  unfold history at h
  grind

def flawed (reporter source : Person) (required announced : Prop) :=
  reporter = amemar ∧ source = «rav-yosef-b-chiyya» ∧ required ∧ ¬ announced

theorem omission_alone :
    ¬ ∃ check : Prop → Prop, ∀ needed announced : Prop,
      (check announced ↔ flawed amemar «rav-yosef-b-chiyya» needed announced) := by
  rintro ⟨f,h⟩
  have yes := (h True False).mpr ⟨rfl,rfl,trivial,id⟩
  exact ((h False False).mp yes).2.2.1

theorem procedural_gap (a b announced : Prop) :
    (¬ (flawed amemar «rav-yosef-b-chiyya» a announced ↔
        flawed amemar «rav-yosef-b-chiyya» b announced)) ↔
    ¬ announced ∧ ¬ (a ↔ b) := by
  simp [flawed]

/-- Two explanations of the local practice: specialized expertise
versus the disparaging nickname given to buyers. Compare predictions
under those hypotheses, without asserting which towns have either. -/
def localReason (reporter source : Person) (stigma : Prop) :=
  reporter = «rav-yosef-bar-minyumi» ∧ source = «rav-nachman-b-yaakov» ∧ stigma

theorem expertise_insufficient :
    ¬ ∃ f : Prop → Prop, ∀ expert stigma,
      (f expert ↔ localReason «rav-yosef-bar-minyumi» «rav-nachman-b-yaakov» stigma) := by
  rintro ⟨f,h⟩
  have v := (h True True).mpr ⟨rfl,rfl,trivial⟩
  exact ((h True False).mp v).2.2

def market (speaker source : Person) (limit delay day : Nat) :=
  (speaker = «rav-yehudah-b-yechezkel» ∧ source = «shmuel-(amora)» ∧
     limit < delay ∧ day = 0) ∨
  (speaker = «rav-chisda» ∧ source = avimi ∧ delay ≤ limit ∧ day = delay)

theorem unique_sale_day (limit delay : Nat) :
    ∃ day, ∀ d, (market «rav-yehudah-b-yechezkel» «shmuel-(amora)» limit delay d ∨
      market «rav-chisda» avimi limit delay d) ↔ d = day := by
  refine ⟨if delay ≤ limit then delay else 0, ?_⟩
  intro d
  simp [market,«rav-yehudah-b-yechezkel»,«rav-chisda»]
  split <;> omega

theorem observed_delay (delay day limit : Nat) (positive : 0 < day)
    (sale : market «rav-yehudah-b-yechezkel» «shmuel-(amora)» limit delay day ∨
            market «rav-chisda» avimi limit delay day) :
    day = delay ∧ day ≤ limit := by
  simp [market,«rav-yehudah-b-yechezkel»,«rav-chisda»] at sale
  omega

end Talmud.CourtAppraisal
