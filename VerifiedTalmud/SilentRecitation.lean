import VerifiedTalmud.Catalog
/-! 15b:10–14. Distinguish two stages of appraisal, before an act and after it. Model the two rulings transmitted by Ḥisda, not every earlier proposed assignment of the baraitot. -/
namespace Talmud.SilentRecitation
open Catalog

def instruction (teacher source : Person) (before after : Prop) :=
  teacher = «rabbi-yehudah-b-ilai» ∧ source = «rabbi-elazar-b-azaryah» ∧ ¬ before ∧ after

def supports (reporter : Person) (before after : Prop) := reporter = «rav-chisda» ∧ instruction «rabbi-yehudah-b-ilai» «rabbi-elazar-b-azaryah» before after

theorem stages (b a : Prop) :
    supports «rav-chisda» b a ↔ ¬ b ∧ a := by simp [supports,instruction]

theorem firstOnly : ∃ b a : Prop, ¬ b ∧ ¬ supports «rav-chisda» b a := by
  exact ⟨False,False,id,by simp [stages]⟩

theorem lastOnly : ∃ b a : Prop, a ∧ ¬ instruction «rabbi-yehudah-b-ilai» «rabbi-elazar-b-azaryah» b a := by
  exact ⟨True,True,trivial,by simp [instruction]⟩

end Talmud.SilentRecitation
