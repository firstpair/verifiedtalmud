import VerifiedTalmud.Catalog

/-!
SOURCE: Tamid 27a:2–9,12–16 and 27b:1–4. The first issue concerns
the arithmetic of a biblical list. Rav Yehuda of Sura is one
attribution, a baraita the other. Abaye treats a repetition as
emphatic. The companion explanation and the mixed classification
are anonymous. Keep them separate from the use of Rabbi Yehoshua
ben Levi's observation about biblical terminology.
MODELING: The second issue tests an inference about folded vestments.
Only the mixed-fabric objection is modeled. Its failure does not
establish permission to benefit from sacred clothing. The initial
report is cited through two identifiable links. No speculative
expansion of the abbreviated first name is required.
-/

namespace Talmud.TempleCounts
open Catalog

/-- The unadjusted reading of the six entries in Chronicles. -/
def tally (speaker : Person) (total : Nat) :=
  speaker = «rav-yehuda-of-sura» ∧ total = 6+4+4+(2+2)+4+2

def adjusted (speaker : Person) (total repeated companions priests levites : Nat) :=
  tally speaker total ∧ (repeated = 0 ∨ repeated = 2) ∧ companions ≤ 1 ∧
    (priests = 0 ∨ priests = 3) ∧ repeated + companions + priests + levites = total

theorem exhaustive (n r c p : Nat) :
    adjusted «rav-yehuda-of-sura» n r c p 21 ↔
    n = 24 ∧ ((r = 2 ∧ c = 1 ∧ p = 0) ∨ (r = 0 ∧ c = 0 ∧ p = 3)) := by
  simp [adjusted, tally]
  omega

def emphasis (sage : Person) (total reduced : Nat) :=
  sage = «abaye» ∧ total = reduced + 2

theorem first_step (n k : Nat) (h : tally «rav-yehuda-of-sura» n)
    (a : emphasis «abaye» n k) :
    k ≠ 21 ∧ ∀ c : Nat, k = 21+c ↔ c = 1 := by
  unfold tally at h
  unfold emphasis at a
  exact ⟨by omega, fun c => by omega⟩

theorem incompatible_adjustments (n r c p : Nat)
    (h : adjusted «rav-yehuda-of-sura» n r c p 21)
    (a : emphasis «abaye» n (n-r)) : c = 1 ∧ p = 0 := by
  rw [exhaustive] at h
  unfold emphasis at a
  omega

/-- Rava adduces Rabbi Natan's correspondence with the stated
minimum, not a count inferred from the actual number serving. -/
def gateInference (interpreter teacher : Person) (minimum mount court : Nat) :=
  interpreter = «rava» ∧ teacher = «rabbi-natan-habavli» ∧
    minimum = 13 ∧ mount + court = minimum

theorem distinct_count (n g : Nat)
    (h : gateInference «rava» «rabbi-natan-habavli» n 5 g) :
    g = 8 ∧ g ≠ 7 ∧ g ≠ 5 := by
  unfold gateInference at h
  omega

theorem excess_treasurers (minimum court actual : Nat)
    (h : gateInference «rava» «rabbi-natan-habavli» minimum 5 court)
    (bound : actual ≥ minimum) :
    (actual - 5 = court ↔ actual = minimum) ∧ actual - 5 ≥ court := by
  unfold gateInference at h
  omega

/-- Only the range from direct contact to the cited ten layers is
tested. The intermediate cases interpolate the stated endpoints. -/
def blocked (reporter transmitter : Person) (under mixed : Prop) (layers : Nat) :=
  reporter = «rebbi-yossi-b-shaul» ∧ transmitter = «rabbi-yehoshua-b-levi» ∧
  under ∧ mixed ∧ layers ≤ 10

def narrowed (interpreter precedent : Person) (under mixed stiff : Prop) (layers : Nat) :=
  interpreter = «rav-ashi» ∧ precedent = «rav-huna-b-r-yehoshua» ∧
  blocked «rebbi-yossi-b-shaul» «rabbi-yehoshua-b-levi» under mixed layers ∧ ¬ stiff

def attribution3 : List String := ["וכי", "תימא", "דמפסיק", "מידי", "והאמר", "ר\"ש", "א\"ר", "יהושע", "בן", "לוי", "א\"ר", "יוסי", "בן", "שאול", "משום", "קהלא", "קדישא", "שבירושלים", "אפילו", "עשר", "מצעות", "זו", "על", "גב", "זו", "וכלאים", "תחתיהן", "אסור", "לישן", "עליהן", "אלא", "ש\"מ", "נגד", "ראשיהן"]
def beitzahParallel : List String := ["וכ\"ת", "דמפסיק", "מידי", "ביני", "ביני", "והאמר", "ר'", "שמעון", "בן", "פזי", "א\"ר", "יהושע", "בן", "לוי", "אמר", "ר'", "יוסי", "בן", "שאול", "אמר", "רבי", "משום", "קהלא", "קדישא", "דבירושלים", "אפילו", "עשר", "מצעות", "זו", "על", "גבי", "זו", "וכלאים", "תחתיהן", "אסור", "לישן", "עליהם", "(משום", "שנאמר", "לא", "יעלה", "עליך)"]
def yomaParallel : List String := ["וכ\"ת", "דמפסיק", "ליה", "מידי", "ביני", "ביני", "והאמר", "ר\"ש", "בן", "פזי", "אמר", "ר'", "יהושע", "בן", "לוי", "אמר", "רבי", "משום", "קהלא", "קדישא", "שבירושלים", "אפי'", "עשר", "מצעות", "זו", "על", "גב", "זו", "וכלאים", "תחתיהן", "אסור", "לישן", "עליהן", "אלא", "לאו", "שמע", "מינה", "כנגד", "ראשיהן", "שמע", "מינה"]

abbrev parallelReporter (p : Person) :=
  p = «rabbi-shimon-b-pazzi» ∧
  (attribution3.drop 5).take 1 = ["ר\"ש"] ∧
  (beitzahParallel.drop 6).take 4 = ["ר'","שמעון","בן","פזי"] ∧
  (yomaParallel.drop 7).take 3 = ["ר\"ש","בן","פזי"] ∧
  (attribution3.drop 7).take 3 = (beitzahParallel.drop 11).take 3 ∧
  (attribution3.drop 7).take 3 = (yomaParallel.drop 12).take 3 ∧
  (attribution3.drop 19).take 11 = (yomaParallel.drop 22).take 11 ∧
  (attribution3.drop 19).take 4 = (beitzahParallel.drop 26).take 4 ∧
  (attribution3.drop 25).take 4 = (beitzahParallel.drop 32).take 4

theorem layers_irrelevant (u m : Prop) (x y : Nat) (hx : x ≤ 10) (hy : y ≤ 10) :
    parallelReporter «rabbi-shimon-b-pazzi» ∧
    (blocked «rebbi-yossi-b-shaul» «rabbi-yehoshua-b-levi» u m x ↔
    blocked «rebbi-yossi-b-shaul» «rabbi-yehoshua-b-levi» u m y) := by
  refine ⟨by decide, ?_⟩
  simp [blocked, hx, hy]

theorem exception_exact (u m s : Prop) (n : Nat) (h : n ≤ 10) :
    (blocked «rebbi-yossi-b-shaul» «rabbi-yehoshua-b-levi» u m n ∧
     ¬ narrowed «rav-ashi» «rav-huna-b-r-yehoshua» u m s n) ↔
    u ∧ m ∧ s := by
  simp [narrowed, blocked, h]
  grind

theorem placement_inference (m s : Prop) (n : Nat) (h : n ≤ 10) :
    (∀ u : Prop, ¬ narrowed «rav-ashi» «rav-huna-b-r-yehoshua» u m s n → ¬ u) ↔
    m ∧ ¬ s := by
  simp only [narrowed, blocked, eq_self, true_and, h, and_true]
  constructor
  · intro hyp
    have := hyp True
    grind
  · intro hyp u
    grind

theorem literal_counterexample :
    blocked «rebbi-yossi-b-shaul» «rabbi-yehoshua-b-levi» True True 10 ∧
    ¬ narrowed «rav-ashi» «rav-huna-b-r-yehoshua» True True True 10 ∧
    ¬ narrowed «rav-ashi» «rav-huna-b-r-yehoshua» True False False 0 := by
  simp [blocked, narrowed]

end Talmud.TempleCounts
