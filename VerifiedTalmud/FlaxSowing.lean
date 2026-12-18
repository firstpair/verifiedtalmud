import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FlaxSowing
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:1:11.
MODELING: Abin’s account of the same plot sown with three times as much flax as wheat. Count quarter measures and assume linear scaling across identical plots. -/

def sameArea (p : Person) (wheat : Nat) (flax : Nat) := p=«rabbi-abun-jerusalem» ∧ flax=3*wheat

def attribution11 : List String := ["רִבִּי", "אָבִין", "וְרִבִּי", "חֲנִינָה", "תְּרַוֵּיהוֹן", "אָמְרִין", "סְאָה", "חוֹלֶקֶת", "בֵּינֵיהוֹן", "וְרוֹבַע", "סְאָה", "אָסוּר", "בִּשְׁלֹשֶׁת", "קַבִּין", "וְרוֹבַע", "שְׁלֹשֶׁת", "קַבִּין", "אָסוּר", "בִּסְאָה.", "רוֹבַע", "סְאָה", "אָסוּר", "בְּתִשְׁעָת", "קַבִּין", "וְרוֹבַע", "תִּשְׁעַת", "קַבִּין", "אֲסוּרִין", "בִּסְאָה.", "שְׁלֹשֶׁת", "רְבָעִים", "שֶׁל", "פִּשְׁתָּן", "אוֹסְרִין", "בִּסְאָה.", "הֵיךְ", "עֲבִידָא.", "אֲתַר", "דִּזְרַע", "רוֹבַע", "דְּחִיטִּין", "זְרַע", "תְּלָתָא", "רוֹבָעִין", "דְּכִיתָּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution11.drop 2).take 2 = ["וְרִבִּי", "חֲנִינָה"]) else
  false

theorem coverageGap (wheat : Nat) (flax : Nat) (stock : Nat) : (participant «rabbi-chanina-b-chama» = true) ∧
    (sameArea «rabbi-abun-jerusalem» wheat flax → (wheat≤stock ∧ stock<flax ↔ wheat≤stock ∧ stock<3*wheat)) := by
  refine ⟨by decide, ?_⟩
  unfold sameArea at *
  grind

theorem additionalStock (wheat : Nat) (flax : Nat) (stock : Nat) : (participant «rabbi-chanina-b-chama» = true) ∧
    (sameArea «rabbi-abun-jerusalem» wheat flax → stock=wheat → flax-stock=2*stock) := by
  refine ⟨by decide, ?_⟩
  unfold sameArea at *
  grind

end Talmud.FlaxSowing
