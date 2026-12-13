import VerifiedTalmud.Catalog
/-! 2:3:17. Rabbi Idi reports a restriction on standing in prayer at a high place. Holding the location fixed, both posture and prayer are required for this particular case. The appeal to the depths accompanies a height distinction. Moving down changes the modeled violation exactly for someone standing in prayer. -/
namespace Talmud.DepthsPrayerHeight
open Catalog

def words : List String := ["רִבִּי", "אִידִי", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בְּרִבִּי", "יוֹסֵה", "לֹא", "יַעֲמוֹד", "אָדָם", "בְּמָקוֹם", "גָּבוֹהַּ", "וְיִתְפַּלֵּל.", "מַה", "טַעַם", "אָמַר", "רִבִּי", "אַבָּא", "בְּרֵיהּ", "דְּרַב", "פַּפַּי", "מִמַּעֲמַקִּים", "קָרָאתִיךָ", "יי."]

def breach (elevated standing praying : Bool) := elevated && standing && praying

theorem textualCase (s p : Bool) :
    ((words.drop 0).take 13 = ["רִבִּי", "אִידִי", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בְּרִבִּי", "יוֹסֵה", "לֹא", "יַעֲמוֹד", "אָדָם", "בְּמָקוֹם", "גָּבוֹהַּ", "וְיִתְפַּלֵּל."]) ∧
    (breach true s p = true ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s p : Bool) :
    ((words.drop 13).take 11 = ["מַה", "טַעַם", "אָמַר", "רִבִּי", "אַבָּא", "בְּרֵיהּ", "דְּרַב", "פַּפַּי", "מִמַּעֲמַקִּים", "קָרָאתִיךָ", "יי."]) ∧
    (breach true s p ≠ breach false s p ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.DepthsPrayerHeight
