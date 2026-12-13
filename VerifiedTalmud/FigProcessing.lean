import VerifiedTalmud.Catalog

namespace Talmud.FigProcessing
open Catalog

/- SOURCE: Jerusalem Maasrot 1:5:1–3. Hananiah son of Rabbi
Yasa confines the dispute about smoothing a fig cake to produce
whose obligation arises by rabbinic enactment. Whether smoothing
with grapes prepares the produce for susceptibility to impurity
is a separate question.

MODELING: keep the source of obligation independent of the
fruit used. Evaluate the two tests separately, even when the
action was not allowed. -/
inductive Origin where | scriptural | rabbinic
  deriving DecidableEq
open Origin

def maySmooth (via : Person) (side : Option Person) (o : Origin) :=
  via = «hananiah-b-rebbi-yasa» ∧ side = none ∧ o = rabbinic

def preparedByGrapes (side : Option Person) := side = some «rabbi-yehudah-b-ilai»

theorem boundary (o : Origin) :
    (maySmooth «hananiah-b-rebbi-yasa» none o ∧
      ¬ maySmooth «hananiah-b-rebbi-yasa» (some «rabbi-yehudah-b-ilai») o) ↔ o = rabbinic := by
  simp [maySmooth]

theorem distinct_tests (side : Option Person)
    (known : side = none ∨ side = some «rabbi-yehudah-b-ilai») :
    (maySmooth «hananiah-b-rebbi-yasa» side rabbinic ↔ ¬ preparedByGrapes side) ∧
    ¬ maySmooth «hananiah-b-rebbi-yasa» side scriptural := by
  rcases known with rfl | rfl <;> simp [maySmooth,preparedByGrapes]

theorem no_inference_from_ban :
    ¬ ∃ infer : Prop → Prop, ∀ side,
      (side = none ∨ side = some «rabbi-yehudah-b-ilai») →
      (infer (maySmooth «hananiah-b-rebbi-yasa» side scriptural) ↔ preparedByGrapes side) := by
  rintro ⟨f,h⟩
  have a := h none (Or.inl rfl)
  have b := h (some «rabbi-yehudah-b-ilai») (Or.inr rfl)
  simp [maySmooth,preparedByGrapes] at a b
  contradiction

/- SOURCE: :4–5. Rabbi's reply mentions figs and grapes.
The English in :5 drops "and grapes" though it occurs in
Hebrew and in both witnesses in :4. Rabbi Yaakov bar Zavdi in
Rabbi Abbahu's name distinguishes Sabbath and tithes.

MODELING: record the scope of possible set-aside status only.
No individual batch is declared set aside. -/
inductive Produce where | figs | grapes | dates | other
  deriving DecidableEq
open Produce

inductive Context where | sabbath | tithes
  deriving DecidableEq
open Context

def possible (via teacher : Person) (c : Context) (x : Produce) :=
  via = «rabbi-yaakov-b-zavdi» ∧ teacher = «rabbi-abahu» ∧
  (c = tithes ∨ x = figs ∨ x = grapes)

theorem scope_change (x : Produce) :
    (possible «rabbi-yaakov-b-zavdi» «rabbi-abahu» tithes x ∧
     ¬ possible «rabbi-yaakov-b-zavdi» «rabbi-abahu» sabbath x) ↔ x = dates ∨ x = other := by
  cases x <;> simp [possible]

def inferableBan (r : Produce → Prop) :=
  ∀ x, r x → possible «rabbi-yaakov-b-zavdi» «rabbi-abahu» sabbath x

theorem excluded_but_not_forced (x : Produce) :
    (∀ r, inferableBan r → ¬ r x) ↔ x ≠ figs ∧ x ≠ grapes := by
  constructor
  · intro h
    have := h (possible «rabbi-yaakov-b-zavdi» «rabbi-abahu» sabbath) (fun _ a => a)
    simpa [possible] using this
  · rintro ⟨a,b⟩ r h hr
    have := h x hr
    simp [possible,a,b] at this

theorem retrieval_does_not_identify :
    ∃ r, inferableBan r ∧ ¬ r dates ∧ ¬ r figs ∧ r grapes := by
  refine ⟨fun x => x = grapes,?_,by decide,by decide,rfl⟩
  rintro _ rfl
  simp [possible]

/- SOURCE: :6. The final explanation identifies the otherwise
anonymous rule as Rabbi Meir's, changing the comparison with
Rabbi Yose. Model only this local use of the two defaults. -/
def selected (identified : Option Person) (side : Option Person) :=
  (identified = none ∧ side = none) ∨
  (identified = some «rabbi-meir» ∧ side = some «rabbi-yose-b-chalafta»)

theorem attribution_matters (x y : Option Person)
    (a : selected none x) (b : selected (some «rabbi-meir») y) :
    x ≠ y ∧ y = some «rabbi-yose-b-chalafta» := by
  simp [selected] at a b
  simp [a,b]

end Talmud.FigProcessing
