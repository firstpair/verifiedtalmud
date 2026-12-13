import VerifiedTalmud.Catalog

namespace Talmud.KetubahDocumentScope
open Catalog

/- SOURCE: Ketubot 104b:1–2.
MODELING: Test the two branches of Rav Nahman bar Hisda's question against the reported perpetual collection with a document. CollectA and collectB are outcomes after the disputed interval. Assume that report applies to both for this inference only. -/

def common (document : Prop) (collectA : Prop) (collectB : Prop) := document → collectA ∧ collectB

def question (p : Person) (collectA : Prop) (collectB : Prop) := p=«rav-nahman-b-hisda» ∧ ¬(collectA ↔ collectB)

theorem eliminatingABranch (document : Prop) (collectA : Prop) (collectB : Prop) : common document collectA collectB → question «rav-nahman-b-hisda» collectA collectB → ¬document := by
  unfold common question at *
  grind

theorem burdenOfReconciliation (document : Prop) (collectA : Prop) (collectB : Prop) : document → question «rav-nahman-b-hisda» collectA collectB → ¬common document collectA collectB ∧ (¬collectA ↔ collectB) := by
  unfold common question at *
  grind

end Talmud.KetubahDocumentScope
