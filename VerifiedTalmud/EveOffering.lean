import VerifiedTalmud.Catalog
/-! 1:4:2. Distinguish the two obligations in the objection, then formalize the timing dilemma on a Sabbath. No exclusion of the concluding priestly case. -/
namespace Talmud.EveOffering
open Catalog

def opening : List String := ["שַׁלְמֵי", "חֲגִיגָה", "שֶׁשְּׁחָטָן", "מֵעֶרֶב", "הָרֶגֶל", "אֵינוֹ", "יוֹצֵא", "בָהֶן", "יְדֵי", "חוֹבָתוֹ", "בָּרֶגֶל."]
def objection : List String := ["שַׁלְמֵי", "חֲגִיגָה", "שֶׁשְּׁחָטָן", "מֵעֶרֶב", "הָרֶגֶל", "אֵינוֹ", "יוֹצֵא", "בָהֶן", "יְדֵי", "חוֹבָתוֹ", "בָּרֶגֶל."]

def accepted (p : Person) (festival : Prop) := p = «rabbi-elazar-b-pedat» ∧ festival
def available (festival sabbath : Prop) := festival → ¬sabbath
theorem dilemma (s : Prop) :
    (∃ f : Prop, accepted «rabbi-elazar-b-pedat» f ∧ available f s) ↔ ¬s :=
  ⟨fun ⟨_,a,b⟩ => b a.2, fun h => ⟨True,⟨rfl,trivial⟩,fun _ => h⟩⟩
theorem eitherSide (f : Prop) : available f True → ¬accepted «rabbi-elazar-b-pedat» f :=
  fun h a => h a.2 trivial
def letters (w : String) := w.toList.filter fun c => 0x05D0 ≤ c.toNat && c.toNat ≤ 0x05EA
theorem repeated : opening.map letters = objection.map letters ∧ opening.length = 11 ∧
    opening.take 2 = objection.take 2 ∧ opening.drop 3 = objection.drop 3 ∧
    opening[2]? ≠ objection[2]? := by decide

end Talmud.EveOffering
