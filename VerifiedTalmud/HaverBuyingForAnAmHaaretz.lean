import VerifiedTalmud.Catalog
/-! 6:8:1. The first flag says he specified which item was whose, the second that the items became mixed. Buying without specifying, he is free. Then he must tithe, even if there are a hundred. -/
namespace Talmud.HaverBuyingForAnAmHaaretz
open Catalog

def words : List String := ["משנה:", "עַם", "הָאָרֶץ", "שֶׁאָמַר", "לְחָבֵר", "קַח", "לִי", "אֲגוּדַת", "יֶרֶק", "קַח", "לִי", "קְלוֹסְקִין", "אֶחָד", "לוֹקֵחַ", "סְתָם", "פָּטוּר.", "אִם", "אָמַר", "זוּ", "שֶׁלִּי", "וְזוּ", "שֶׁל", "חֲבֵירִי", "וְנִתְעָרְבוּ", "חַיָיב", "לְעַשֵּׂר", "אֲפִילוּ", "הֵן", "מֵאָה."]

abbrev mustTithe (specified mixed : Bool) : Bool := specified && mixed

theorem textualCase (m : Bool) :
    ((words.drop 12).take 3 = ["אֶחָד", "לוֹקֵחַ", "סְתָם"]) ∧
    (mustTithe false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 20).take 6 = ["וְזוּ", "שֶׁל", "חֲבֵירִי", "וְנִתְעָרְבוּ", "חַיָיב", "לְעַשֵּׂר"]) ∧
    (mustTithe true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HaverBuyingForAnAmHaaretz
