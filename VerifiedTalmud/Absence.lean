import VerifiedTalmud.Catalog

/-!
# Megillah 16b:20–17a:7

MODELING: follow the sugya's additive whole-year chronology. A year
is twelve months for its calculation of the return journey. The
arithmetic is conditional on the readings in the passage. It does
not establish historical dates or the reason for a punishment.
-/

namespace Talmud.Absence
open Catalog
set_option autoImplicit false

/-! ## Counting from the births, 17a:1–2 -/

/-- SOURCE: the three ages cited from Genesis 16:16, 21:5 and 25:26.
The function supplies birth years from an arbitrary common origin. -/
def births (father mother elder younger twinA twinB : Person)
    (born : Person → Nat) : Prop :=
  father = «abraham» ∧ mother = «hagar» ∧ elder = «ishmael» ∧ younger = «isaac» ∧
  twinA = «jacob» ∧ twinB = «esau» ∧
  born elder = born father + 86 ∧ born younger = born father + 100 ∧
  born twinA = born younger + 60 ∧ born twinB = born twinA

theorem ages_at_twins (born : Person → Nat)
    (h : births «abraham» «hagar» «ishmael» «isaac» «jacob» «esau» born) :
    born «ishmael» + 14 = born «isaac» ∧
    born «ishmael» + 74 = born «jacob» ∧ born «jacob» = born «esau» := by
  unfold births at h
  omega

/-- SOURCE: Jacob's blessing and Ishmael's death are placed in
the same period. The dating is an explicit premise. -/
theorem blessing_age (born : Person → Nat) (blessing age : Nat)
    (h : births «abraham» «hagar» «ishmael» «isaac» «jacob» «esau» born)
    (sameYear : blessing = born «ishmael» + 137)
    (ageAt : blessing = born «jacob» + age) : age = 63 := by
  have gap := (ages_at_twins born h).2.1
  omega

/-- MODELING: record just the order of the events in the interpretation
of Mahalath's marriage. Within a single year, the events need not
coincide. Test whether this ordering alone supplies a numerical date. -/
def weddingOrder (father daughter brother groom : Person)
    (blessing betrothal death wedding : Nat) : Prop :=
  father = «ishmael» ∧ daughter = «machalat» ∧ brother = «nebaioth» ∧
  groom = «esau» ∧ blessing ≤ betrothal ∧ betrothal ≤ death ∧ death ≤ wedding

theorem order_does_not_date (year gap : Nat) :
    ∃ betrothal wedding, weddingOrder «ishmael» «machalat» «nebaioth» «esau»
      year betrothal (year + gap) wedding := by
  exact ⟨year, year + gap, by simp [weddingOrder]⟩

/-! ## Reconciling the two age calculations, 17a:3–5 -/

/-- SOURCE: count fourteen years from reaching the well to Joseph's
birth, thirty until Joseph stands before Pharaoh, seven of plenty and
two of famine. The age stated to Pharaoh is 130. -/
def egypt (father son king : Person) (well birth court arrival : Nat) : Prop :=
  father = «jacob» ∧ son = «joseph» ∧ king = «pharaoh» ∧
  birth = well + 14 ∧ court = birth + 30 ∧ arrival = court + 7 + 2

theorem missing_years (gap birth court : Nat) :
    egypt «jacob» «joseph» «pharaoh» (63 + gap) birth court 130 ↔
    gap = 14 ∧ birth = 91 ∧ court = 121 := by
  simp [egypt]
  omega

theorem omitted_interval (birth court arrival : Nat)
    (h : egypt «jacob» «joseph» «pharaoh» 63 birth court arrival) :
    arrival = 116 ∧ arrival + 14 = 130 := by
  unfold egypt at h
  omega

/-- SOURCE: Eber dies two years after Jacob reaches Aram. The
catalog key for Eber is an identifier only, not a claim about descent. -/
def eberDeath (traveler teacher : Person) (well age : Nat) : Prop :=
  traveler = «jacob» ∧ teacher = «eber-the-son-of-shem» ∧ age = well + 2

theorem at_eber_death (well birth court age : Nat)
    (h : egypt «jacob» «joseph» «pharaoh» well birth court 130)
    (d : eberDeath «jacob» «eber-the-son-of-shem» well age) :
    well = 77 ∧ age = 79 ∧ age + 12 = birth := by
  unfold egypt at h
  unfold eberDeath at d
  omega

/-! ## The two absences, 16b:20 and 17a:6–7 -/

/-- SOURCE: Joseph was away twenty-two years. Jacob spent twenty
years with Laban. MODELING: count the entire stay and both stops,
with an adjustable exclusion from the study period only. -/
def equalAbsences (traveler host son : Person)
    (study excluded sukkot bethel : Nat) : Prop :=
  traveler = «jacob» ∧ host = «laban» ∧ son = «joseph» ∧
  excluded ≤ study ∧ 12 * (study - excluded + 20) + sukkot + bethel = 12 * 22

theorem route_forces_exclusion (study excluded : Nat) :
    equalAbsences «jacob» «laban» «joseph» study excluded 18 6 ↔
    excluded = study := by
  simp [equalAbsences]
  omega

theorem return_duration (study sukkot bethel : Nat) :
    equalAbsences «jacob» «laban» «joseph» study study sukkot bethel ↔
      sukkot + bethel = 24 := by
  simp [equalAbsences]
  omega

/-- The age calculation uniquely identifies the study interval.
The absence comparison alone would permit any fully excluded stay. -/
theorem combined_constraints (study excluded : Nat) :
    ((∃ birth court, egypt «jacob» «joseph» «pharaoh» (63 + study) birth court 130) ∧
      equalAbsences «jacob» «laban» «joseph» study excluded 18 6) ↔
    study = 14 ∧ excluded = 14 := by
  rw [route_forces_exclusion]
  simp only [missing_years]
  constructor
  · rintro ⟨⟨_, _, h, _⟩, same⟩
    exact ⟨h, same.trans h⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨91, 121, rfl, rfl, rfl⟩, rfl⟩

/-- SOURCE: Rabba reports Rav Yitzhak bar Shmuel bar Marta's exclusion
of the entire stay in Eber's house. Keep elapsed and counted years apart. -/
def excludesStudy (reporter authority teacher : Person)
    (study total counted : Nat) : Prop :=
  reporter = «rabbah-b-nachmani» ∧ authority = «rav-yitzhak-b-shmuel-b-marta» ∧
  teacher = «eber-the-son-of-shem» ∧ total = study + counted

theorem thirty_six_years (study total : Nat)
    (h : ∃ birth court, egypt «jacob» «joseph» «pharaoh» (63 + study) birth court 130)
    (d : excludesStudy «rabbah-b-nachmani» «rav-yitzhak-b-shmuel-b-marta»
      «eber-the-son-of-shem» study total 22) : total = 36 := by
  obtain ⟨birth, court, journey⟩ := h
  have length := (missing_years _ _ _).mp journey
  unfold excludesStudy at d
  omega

end Talmud.Absence
