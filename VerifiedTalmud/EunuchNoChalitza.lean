import VerifiedTalmud.Catalog
/-! 8:5:1. Neither. Neither. -/
namespace Talmud.EunuchNoChalitza
open Catalog

def words : List String := ["משנה:", "הַסָּרִיס", "לֹא", "חוֹלֵץ", "וְלֹא", "מְיַיבֵּם", "וְכֵן", "אַיילוֹנִית", "לֹא", "חוֹלֶצֶת", "וְלֹא", "מִתְיָיבֶּמֶת.", "הַסָּרִיס", "שֶׁחָלַץ", "לִיבִמְתּוֹ", "לֹא", "פְסָלָהּ", "בְּעָלָהּ", "פְּסָלָהּ", "מִפְּנֵי", "שֶׁהִיא", "בְּעִילַת", "זְנוּת.", "וְכֵן", "אַיְילוֹנִית", "שֶׁחָלְצוּ", "לָהּ", "אַחִין", "לֹא", "פְסָלוּהָ.", "בְּעָלוּהָ", "פְּסָלוּהָ", "מִפְּנֵי", "שֶׁבְּעִילָתָהּ", "בְּעִילַת", "זְנוּת."]

abbrev chalitza5464 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 5 = ["הַסָּרִיס", "לֹא", "חוֹלֵץ", "וְלֹא", "מְיַיבֵּם"]) ∧
    (chalitza5464 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["וְכֵן", "אַיילוֹנִית", "לֹא", "חוֹלֶצֶת", "וְלֹא", "מִתְיָיבֶּמֶת."]) ∧
    (chalitza5464 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EunuchNoChalitza
