import VerifiedTalmud.Catalog
/-! 8:8:1. The flag says whether bodily. Exempt. -/
namespace Talmud.BlindMyEyeOnCondition
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "סַמֵּא", "אֵת", "עֵינִי", "קְטַע", "אֶת", "יָדִי", "שַׁבֵּר", "אֶת", "רַגְלִי", "חַיָיב", "עַל", "מְנָת", "לִפְטוֹר", "חַיָיב.", "קְרַע", "אֶת", "כְּסוּתִי", "שַׁבֵּר", "אֶת", "כַּדִּי", "חַיָיב.", "עַל", "מְנָת", "לִפְטוֹר", "פָּטוּר.", "עֲשֵׂה", "כֵן", "לְאִישׁ", "פְּלוֹנִי", "עַל", "מְנָת", "לִפְטוֹר", "חַיָיב", "בֵּין", "בְּגוּפוֹ", "בֵּין", "בְּמָמוֹנוֹ."]

abbrev liable5703 (body : Bool) : Bool := body

theorem textualCase  :
    ((words.drop 1).take 11 = ["הָאוֹמֵר", "סַמֵּא", "אֵת", "עֵינִי", "קְטַע", "אֶת", "יָדִי", "שַׁבֵּר", "אֶת", "רַגְלִי", "חַיָיב"]) ∧
    (liable5703 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 4 = ["עַל", "מְנָת", "לִפְטוֹר", "פָּטוּר."]) ∧
    (liable5703 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlindMyEyeOnCondition
