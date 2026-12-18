import VerifiedTalmud.Catalog
/-! 4:1:1. Hold the prior halitzah and subsequent birth fixed. The first two fields are the two permissions, and the third records disqualification from marrying a priest. A proposed triple consists of his permission, her permission and disqualification. Check that each consistent triple has a birth outcome in this model. -/
namespace Talmud.PregnancyDiscoveredAfterHalitzah
open Catalog

def words : List String := ["משנה:", "הַחוֹלֵץ", "לִיבִמְתּוֹ", "וְנִמְצֵאת", "מְעוּבֶּרֶת", "וְיָלְדָה", "בִּזְמַן", "שֶׁהַוְולָד", "שֶׁלְּקַיָימָא", "הוּא", "מוּתָּר", "בִּקְרוֹבוֹתֶיהָ", "וְהִיא", "מוּתֶּרֶת", "בִּקְרוֹבָיו.", "וְלֹא", "פְסָלָהּ", "מִן", "הַכְּהוּנָּה.", "אֵין", "הַוְולָד", "שֶׁלְּקַיָימָא", "הוּא", "אָסוּר", "בִּקְרוֹבוֹתֶיהָ", "וְהִיא", "אֲסוּרָה", "בִּקְרוֹבָיו.", "וּפְסָלָהּ", "מִן", "הַכְּהוּנָּה."]

abbrev effects1843 (viable : Bool) := (viable, viable, !viable)

theorem textualCase (v : Bool) :
    ((words.drop 6).take 9 = ["בִּזְמַן", "שֶׁהַוְולָד", "שֶׁלְּקַיָימָא", "הוּא", "מוּתָּר", "בִּקְרוֹבוֹתֶיהָ", "וְהִיא", "מוּתֶּרֶת", "בִּקְרוֹבָיו."] ∧
     (words.drop 19).take 9 = ["אֵין", "הַוְולָד", "שֶׁלְּקַיָימָא", "הוּא", "אָסוּר", "בִּקְרוֹבוֹתֶיהָ", "וְהִיא", "אֲסוּרָה", "בִּקְרוֹבָיו."]) ∧
    ((effects1843 v).1 = (effects1843 v).2.1 ∧ ((effects1843 v).1 = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b c : Bool) :
    ((words.drop 15).take 4 = ["וְלֹא", "פְסָלָהּ", "מִן", "הַכְּהוּנָּה."] ∧
     (words.drop 28).take 3 = ["וּפְסָלָהּ", "מִן", "הַכְּהוּנָּה."]) ∧
    ((∃ v, effects1843 v = (a,b,c)) ↔ a = b ∧ b ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.PregnancyDiscoveredAfterHalitzah
