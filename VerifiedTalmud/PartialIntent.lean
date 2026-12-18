import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PartialIntent
open Catalog
set_option autoImplicit false

def eligible (p : Person) (elsewhere : Bool) (intendMore : Option Bool) :=
  (elsewhere = false ∨ p = «rabbi-meir») ∧ intendMore.getD true = true

def attribution2 : List String := ["הלכה:", "הַמַּפְרִישׁ", "מִקְצָת", "תְּרוּמָה", "וּמַעְשְׂרוֹת", "כו׳.", "מָתְנִיתָן", "כְּשֶׁהִפְרִישׁ", "וּבְדַעְתּוֹ", "לְהַפְרִישׁ.", "רִבִּי", "שְׁמוּאֵל", "בְּשֵׁם", "רִבִּי", "זְעִירָא", "מַתְנִיתִין", "בִּסְתָם.", "אָמַר", "רִבִּי", "מָנָא", "קוֹמֵי", "רִבִּי", "יוּדָן", "מַה", "וּפַלִּיג.", "אָמַר", "לֵיהּ", "סְתָמוֹ", "בְּשֶׁהִפְרִישׁ", "וּבְדַעְתּוֹ", "לְהַפְרִישׁ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-samuel» then decide ((attribution2.drop 10).take 2 = ["רִבִּי", "שְׁמוּאֵל"]) else
  if p = «rav-zera» then decide ((attribution2.drop 12).take 3 = ["בְּשֵׁם", "רִבִּי", "זְעִירָא"]) else
  if p = «mana-partial-levy» then decide ((attribution2.drop 18).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yudan» then decide ((attribution2.drop 21).take 2 = ["רִבִּי", "יוּדָן"]) else
  false

theorem difference (site : Bool) (plan : Option Bool) :
    (participant «rebbi-samuel» = true ∧
     participant «rav-zera» = true ∧
     participant «mana-partial-levy» = true ∧
     participant «rabbi-yudan» = true) ∧
    (eligible «rabbi-meir» site plan ∧
    ¬(site = false ∧ plan.getD true = true) ↔ site = true ∧ plan ≠ some false) := by
  refine ⟨by decide, ?_⟩
  cases site <;> cases plan <;> simp [eligible] <;> grind

theorem silence (site : Bool) :
    (participant «rebbi-samuel» = true ∧
     participant «rav-zera» = true ∧
     participant «mana-partial-levy» = true ∧
     participant «rabbi-yudan» = true) ∧
    (eligible «rabbi-meir» site none ∧ eligible «rabbi-meir» site (some true) ∧
    ¬eligible «rabbi-meir» site (some false)) := by
  refine ⟨by decide, ?_⟩
  simp [eligible]

end Talmud.PartialIntent
