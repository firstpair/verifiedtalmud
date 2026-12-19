import VerifiedTalmud.Catalog
/-! 1:5:1. Bull. Exempt. -/
namespace Talmud.CourtErredCommunityActed
open Catalog

def words : List String := ["משנה:", "הוֹרוּ", "בֵית", "דִּין", "שׁוֹגְגִין", "וְעָשׂוּ", "כָל", "הַקָּהָל", "שׁוֹגְגִין", "מְבִיאִין", "פָּר.", "מְזִידִין", "וְעָשׂוּ", "שׁוֹגְגִין", "מְבִיאִין", "כִּשְׂבָּה", "אוֹ", "שְׂעִירָה.", "שׁוֹגְגִין", "וְעָשׂוּ", "מְזִידִין", "הֲרֵי", "אֵילּוּ", "פְטוּרִין:"]

abbrev bull5707 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 10 = ["הוֹרוּ", "בֵית", "דִּין", "שׁוֹגְגִין", "וְעָשׂוּ", "כָל", "הַקָּהָל", "שׁוֹגְגִין", "מְבִיאִין", "פָּר."]) ∧
    (bull5707 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["שׁוֹגְגִין", "וְעָשׂוּ", "מְזִידִין", "הֲרֵי", "אֵילּוּ", "פְטוּרִין:"]) ∧
    (bull5707 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtErredCommunityActed
