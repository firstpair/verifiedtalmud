import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FamilyPresumption
open Catalog
set_option autoImplicit false

def majority (p : Person) (h o : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (o<h)

def attribution4 : List String := ["שְׁמוּאֵל", "אָמַר.", "פּוֹרְשִׁים", "מִן", "הַמְזַנָּה", "וְאֵין", "פּוֹרְשִין", "מִבֵּיתָהּ.", "וְאַתְיָיא", "כָּיי", "דָמַר", "רִבִּי", "יוֹחָנָן.", "אֵשֶׁת", "אִישׁ", "שֶׁזִּינְתָה", "הַוְולָדוֹת", "לַבַּעַל.", "מִפְּנֵי", "שֶׁרוֹב", "בְּעִילוֹת", "מִן", "הַבַּעַל."]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution4.drop 0).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  false

theorem presumption (h o : Nat) (x : majority «rabbi-yochanan-b-napacha» h o) : (participant «shmuel-(amora)» = true) ∧
    (h+h>h+o ∧ h>0) := by
  refine ⟨by decide, ?_⟩
  unfold majority at *
  grind

theorem fragility (h o : Nat) (x : majority «rabbi-yochanan-b-napacha» h o) : (participant «shmuel-(amora)» = true) ∧
    (¬majority «rabbi-yochanan-b-napacha» h (o+1) ↔ h=o+1) := by
  refine ⟨by decide, ?_⟩
  unfold majority at *
  grind

end Talmud.FamilyPresumption
