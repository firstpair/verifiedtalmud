import VerifiedTalmud.Catalog
/-! 1:2:2. Assume the woman was previously eligible for both home life and heave. The pair records those two permissions in order. The warning is expressed in terms of being alone. Leave the outcome of seclusion unspecified by the conversation rule. -/
namespace Talmud.ConversationWithoutSeclusion
open Catalog

def words : List String := ["הלכה:", "כֵּיצַד", "הוּא", "מְקַנֵּא", "לָהּ", "כול׳.", "סוֹף", "דָּבָר", "עַד", "שֶׁתְּדַבֵּר", "עִמּוֹ.", "הָא", "אִם", "נִסְתְּרָה", "עִמּוֹ", "וְלֹא", "דִיבְּרָה", "אֵין", "סְתִירָתָהּ", "כְּלוּם.", "דְּרוּבָּה", "אָתָא", "מֵימוֹר", "לָךְ.", "אֲפִילוּ", "דִיבְּרָה", "עִמּוֹ", "וְלֹא", "נִסְתְּרָה", "אֲדַיִין", "הִיא", "מוּתֶּרֶת", "לְבֵיתָהּ", "וּמוּתֶּרֶת", "לוֹכַל", "בַּתְּרוּמָה.", "לָשׁוֹן", "נָקִי", "הוּא", "מַתְנִיתִין.", "אַל", "תִּתְיַיחֲדִי", "עִם", "אִישׁ", "פְּלוֹנִי."]

abbrev preserved1209 (_talked secluded : Bool) : Option (Bool × Bool) := if secluded then none else some (true,true)

theorem textualCase (t : Bool) :
    ((words.drop 24).take 12 = ["אֲפִילוּ", "דִיבְּרָה", "עִמּוֹ", "וְלֹא", "נִסְתְּרָה", "אֲדַיִין", "הִיא", "מוּתֶּרֶת", "לְבֵיתָהּ", "וּמוּתֶּרֶת", "לוֹכַל", "בַּתְּרוּמָה."]) ∧
    (preserved1209 t false = some (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    ((words.drop 36).take 9 = ["לָשׁוֹן", "נָקִי", "הוּא", "מַתְנִיתִין.", "אַל", "תִּתְיַיחֲדִי", "עִם", "אִישׁ", "פְּלוֹנִי."]) ∧
    (preserved1209 false s = some (true,true) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConversationWithoutSeclusion
