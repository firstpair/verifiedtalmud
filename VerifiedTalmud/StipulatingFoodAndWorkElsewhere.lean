import VerifiedTalmud.Catalog
/-! 7:1:4. In the opinion of Rebbi Joḥanan ben Matthew (not in the catalog; his name also ends in a full stop), a man who goes elsewhere to betroth must stipulate with her. The flags mark another place and differing customs. He tells her: on condition that you work so much and eat so much. The flags mark the stipulation and a local custom; with the stipulation she is bound either way. -/
namespace Talmud.StipulatingFoodAndWorkElsewhere
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "בֶּן", "מִתְיָה.", "אָדָם", "שֶׁהָלַךְ", "לְקַדֵּשׁ", "אִשָּׁה", "מִמָּקוֹם", "אַחֵר", "צָרִיךְ", "לְהַתְנוֹת", "עִמָּהּ", "וְלוֹמַר", "לָהּ.", "עַל", "מְנָת", "דְּתַעַבְדִּי", "כֵן", "וְכֵן", "וְתֹאכְלִי", "כֵן", "וְכֵן."]

abbrev mustStipulate (otherPlace : Bool) (customsDiffer : Bool) : Bool := otherPlace && customsDiffer
abbrev bound (stipulated : Bool) (localCustom : Bool) : Bool := stipulated || localCustom

theorem textualCase (c : Bool) :
    ((words.drop 6).take 9 = ["אָדָם", "שֶׁהָלַךְ", "לְקַדֵּשׁ", "אִשָּׁה", "מִמָּקוֹם", "אַחֵר", "צָרִיךְ", "לְהַתְנוֹת", "עִמָּהּ"]) ∧
    (mustStipulate true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    ((words.drop 17).take 5 = ["עַל", "מְנָת", "דְּתַעַבְדִּי", "כֵן", "וְכֵן"]) ∧
    (bound true l = true ∧ bound false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.StipulatingFoodAndWorkElsewhere
