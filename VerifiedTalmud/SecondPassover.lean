import VerifiedTalmud.Catalog
/-! 9:1:1. The flag says whether he was impure or far away. They are exempt from karet; the others liable. -/
namespace Talmud.SecondPassover
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁהָיָה", "טָמֵא", "אוֹ", "בְדֶרֶךְ", "רְחוֹקָה", "וְלֹא", "עָשָׂה", "אֶת", "הָרִאשׁוֹן", "יַעֲשֶׂה", "אֶת", "הַשֵּׁנִי.", "שָׁגַג", "אוֹ", "נֶאֱנַס", "וְלֹא", "עָשָׂה", "אֶת", "הָרִאשׁוֹן", "יַעֲשֶׂה", "אֶת", "הַשֵּׁנִי.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "טָמֵא", "אוֹ", "שֶׁהָיָה", "בְדֶרֶךְ", "רְחוֹקָה", "שֶׁאֵלּוּ", "פְּטוּרִין", "מִן", "הַהִכָּרֵת", "וְאֵלּוּ", "חַיָיבִין", "בַּהִכָּרֵת:"]

abbrev karet2823 (impureOrFar : Bool) : Bool := !impureOrFar

theorem textualCase  :
    ((words.drop 1).take 13 = ["מִי", "שֶׁהָיָה", "טָמֵא", "אוֹ", "בְדֶרֶךְ", "רְחוֹקָה", "וְלֹא", "עָשָׂה", "אֶת", "הָרִאשׁוֹן", "יַעֲשֶׂה", "אֶת", "הַשֵּׁנִי."]) ∧
    (karet2823 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 7 = ["שֶׁאֵלּוּ", "פְּטוּרִין", "מִן", "הַהִכָּרֵת", "וְאֵלּוּ", "חַיָיבִין", "בַּהִכָּרֵת:"]) ∧
    (karet2823 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondPassover
