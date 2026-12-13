import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Taanit 3:10:1–2. MODELING Separate Shimon’s conditional ground for censure from imposing it. In the response, distinguish an earlier righteous person’s decree from another decree. -/
namespace Talmud.ConflictingDecrees
open Catalog

def maternal : List String := ["תּוּגַת", "אִמּוֹ."]
def ashes : List String := ["אַפְרָא", "בְּעֵיינֵי", "אִמֵּיהּ."]

def ground (p : Person) (publicHarm liable : Prop) :=
  p = «shimon-b-shetach» ∧ (publicHarm → liable)
def exchange (p : Person) (priorRighteous suspended : Prop) :=
  p = «shimon-b-shetach» ∧ (priorRighteous → ¬ suspended)
theorem conflict (r s : Prop) (h : exchange «shimon-b-shetach» r s) (hs : s) : ¬ r :=
  fun hr => h.2 hr hs
theorem liable (r s l : Prop) (e : exchange «shimon-b-shetach» r s) (g : ground «shimon-b-shetach» (¬s) l)
    (prior : r) : l := g.2 (e.2 prior)
theorem noConverse : ∃ r s : Prop, exchange «shimon-b-shetach» r s ∧ ¬ r ∧ ¬s :=
  ⟨False,False,⟨rfl,False.elim⟩,id,id⟩
def gloss (p : Person) (w : List String) := p = «rebbi-ludah» ∧ w = ashes
theorem glossLength (w : List String) (h : gloss «rebbi-ludah» w) :
    w.length = 3 ∧ w ≠ maternal := by obtain ⟨_,rfl⟩ := h; decide

end Talmud.ConflictingDecrees
