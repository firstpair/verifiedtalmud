import VerifiedTalmud.Catalog
/-! 3:6:1. The enumeration keeps the two crop afflictions and the two locust terms separate before the final pair. The closing pair remains within the same list. The Mishnah gives the spreading character of the affliction as the reason. -/
namespace Talmud.SixSpreadingCalamities
open Catalog

def words : List String := ["משנה:", "עַל", "אֵילּוּ", "מַתְרִיעִין", "בְּכָל", "מָקוֹם", "וְעַל", "הַשִּׁדָּפוֹן", "וְעַל", "הַיֵּרָקוֹן", "עַל", "הָאַרְבֶּה", "וְעַל", "הֶחָסִיל", "וְעַל", "חַיָּה", "רָעָה", "וְעַל", "הַחֶרֶב", "מַתְרִיעִין", "עָלֶיהָ", "מִפְּנֵי", "שֶׁהִיא", "מַכָּה", "מְהַלֶּכֶת:"]

inductive Calamity where | blight | canker | locust | hasil | beast | war deriving DecidableEq
abbrev listed := [Calamity.blight,.canker,.locust,.hasil,.beast,.war]

theorem textualCase  :
    ((words.drop 6).take 8 = ["וְעַל", "הַשִּׁדָּפוֹן", "וְעַל", "הַיֵּרָקוֹן", "עַל", "הָאַרְבֶּה", "וְעַל", "הֶחָסִיל"] ∧
     (words.drop 14).take 5 = ["וְעַל", "חַיָּה", "רָעָה", "וְעַל", "הַחֶרֶב"]) ∧
    (listed.Nodup ∧ listed.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 5 = ["עַל", "אֵילּוּ", "מַתְרִיעִין", "בְּכָל", "מָקוֹם"] ∧
     (words.drop 21).take 4 = ["מִפְּנֵי", "שֶׁהִיא", "מַכָּה", "מְהַלֶּכֶת:"]) ∧
    (listed.drop 4 = [.beast,.war] ∧ Calamity.war ∈ listed) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixSpreadingCalamities
