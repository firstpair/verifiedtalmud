import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PrecociousStudy
open Catalog
set_option autoImplicit false

def caseOf (p : Person) (e d : Prop) := p=«rabbi-simon» ∧ (e ∧ d)

def attribution13 : List String := ["הוֹסִיפוּ", "עֲלֵיהֶן", "בְּתוּלָה", "צֵיְימָנִית", "וְאַלְמָנָה", "שׁוֹבָבִית", "וְתִינּוֹק", "שֶׁהוּא", "עוֹלֶה", "לֶחֳדָשִׁיו.", "בְּתוּלָה", "צֵיְימָנִית.", "מְצַיְימָה", "אוֹבֶדֶת", "בְּתוּלֶיהָ.", "וְאַלְמָנָה", "שׁוֹבָבִית", "מִי", "חָגְלָה", "נְסִבָת", "שֵׁם", "בִּישׁ.", "וְתִינּוֹק", "שֶׁהוּא", "עוֹלֶה", "לֶחֳדָשִׁיו.", "רִבִּי", "חִלְקִיָּה", "בְשֵׁם", "רִבִּי", "סִימוֹן.", "זֶה", "שֶׁהוּא", "גָדוֹל", "בַּתּוֹרָה", "שֶׁלֹּא", "בְּפִירְקוֹ", "וּמְבַזֶּה", "גְדוֹלִים", "מִמֶּנּוּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "זֶה", "שֶׁהוּא", "בֶן", "תֵשַׁע", "וְאֵיבָרָיו", "נִרְאִין", "כְּבֶן", "שְׁתֵּים", "עֶשְׂרֵה.", "וְהוּא", "בָא", "עַל", "אַחַת", "מִכָּל", "הָעֲרָיוֹת", "שֶׁבַּתּוֹרָה", "וְהֵן", "מֵיתוֹת", "עַל", "יָדָיו", "וְהוּא", "פָטוּר."]

def participant (p : Person) : Bool :=
  if p = «rebbi-hilqiah» then decide ((attribution13.drop 26).take 2 = ["רִבִּי", "חִלְקִיָּה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution13.drop 41).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem contrast (e d b : Prop) : (participant «rebbi-hilqiah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((caseOf «rabbi-simon» e d ∧ ¬b) ↔ e ∧ d ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  unfold caseOf at *
  grind

theorem independent (e d b : Prop) (x : b) : (participant «rebbi-hilqiah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬caseOf «rabbi-simon» e d ↔ (¬e ∨ ¬d) ∧ b) := by
  refine ⟨by decide, ?_⟩
  unfold caseOf at *
  grind

end Talmud.PrecociousStudy
