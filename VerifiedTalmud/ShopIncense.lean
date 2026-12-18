import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ShopIncense
open Catalog
set_option autoImplicit false

def incense (g s b : Prop) := ((g ∧ ¬s → ¬b) ∧ (g ∧ s → b))

def attribution2 : List String := ["הלכה:", "תַּנָּא", "רִבִּי", "יַעֲקֹב", "קוֹמֵי", "רִבִּי", "יִרְמְיָה", "מְבָרְכִין", "עַל", "הַבְּשָׂמִים", "שֶׁל", "גּוֹיִם.", "מַהוּ", "פְלִיג.", "קַיּוֹמוּנָהּ", "[בִּמְעַשֵּׁין]", "לִפְנֵי", "חֲנוּתוֹ."]

def participant (p : Person) : Bool :=
  if p = «jacob-shop-incense» then decide ((attribution2.drop 2).take 2 = ["רִבִּי", "יַעֲקֹב"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution2.drop 5).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem distinguish (g s b : Prop) (x : incense g s b) (h : g) : (participant «jacob-shop-incense» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    ((b ↔ s) ∧ ¬incense g (¬s) b) := by
  refine ⟨by decide, ?_⟩
  unfold incense at *
  by_cases hs : s <;> grind

theorem scope (g s : Prop) : (participant «jacob-shop-incense» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    ((incense g s False ∧ incense g s True) ↔ ¬g) := by
  refine ⟨by decide, ?_⟩
  unfold incense at *
  grind

end Talmud.ShopIncense
