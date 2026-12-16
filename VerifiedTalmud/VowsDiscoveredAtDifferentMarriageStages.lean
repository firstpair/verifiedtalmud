import VerifiedTalmud.Catalog
/-! 2:4:1. The first coordinate represents failure of a betrothal explicitly conditioned on absence of vows. A false output makes no general finding of validity. The second scenario is completed marriage without inquiry. For discovered vows exactly one consequence is specified in each scenario, failure of betrothal or exit without ketubah. -/
namespace Talmud.VowsDiscoveredAtDifferentMarriageStages
open Catalog

def words : List String := ["משנה:", "הַמְקַדֵּשׁ", "אֶת", "הָאִשָּׁה", "עַל", "מְנָת", "שֶׁאֵין", "עָלֶיהָ", "נְדָרִים", "וְנִמְצְאוּ", "עָלֶיהָ", "נְדָרִים", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "כְּנָסָהּ", "סְתָם", "וְנִמְצְאוּ", "עָלֶיהָ", "נְדָרִים", "תֵּצֵא", "שֶׁלֹּא", "בַּכְּתוּבָּה.", "שֶׁכָּל", "הַמּוּמִין", "הַפּוֹסְלִין", "בַּכֹּהֲנִים", "פּוֹסְלִין", "בַּנָּשִׁים."]

abbrev effects1083 (conditional vows : Bool) := (conditional && vows, !conditional && vows)

theorem textualCase (c v : Bool) :
    ((words.drop 1).take 13 = ["הַמְקַדֵּשׁ", "אֶת", "הָאִשָּׁה", "עַל", "מְנָת", "שֶׁאֵין", "עָלֶיהָ", "נְדָרִים", "וְנִמְצְאוּ", "עָלֶיהָ", "נְדָרִים", "אֵינָהּ", "מְקוּדֶּשֶׁת."]) ∧
    ((effects1083 c v).1 = true ↔ c = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

theorem consequence (c : Bool) :
    ((words.drop 14).take 8 = ["כְּנָסָהּ", "סְתָם", "וְנִמְצְאוּ", "עָלֶיהָ", "נְדָרִים", "תֵּצֵא", "שֶׁלֹּא", "בַּכְּתוּבָּה."]) ∧
    ((effects1083 c true).2 = !((effects1083 c true).1)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.VowsDiscoveredAtDifferentMarriageStages
