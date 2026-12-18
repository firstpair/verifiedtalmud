import VerifiedTalmud.Catalog
/-! 5:2:6–7. Model the offered reconciliation. A formerly usable tunnel can become hidden before the return visit. Assume no other impediment in this explanation. A hidden route and an absent route have the same observable result. The text offers the former as a possibility without proving its history. -/
namespace Talmud.TheRouteThatCouldNotBeShownAgain
open Catalog

def paragraph6 : List String := ["חַד", "בַּר", "נַשׁ", "הֲוָה", "קָאִים", "רְדִי.", "פָּסְקָת", "תּוֹרָתֵיהּ", "קוֹמוֹי.", "הֲוָות", "פָרְיָא", "וְהוּא", "פָרֵי", "פָרְיָא", "וְהוּא", "פָרֵי", "עַד", "דְּאִשְׁתְּכָח", "יְהִיב", "בְּבָבֶל.", "אָמְרוּ", "לֵיהּ", "אֵימַת", "נָפְקָת.", "אָמַר", "לוֹן", "יוֹמָא", "דֵין.", "אָמְרִין", "בְּהֵיידָא", "אָתִיתָא.", "אָמַר", "לוֹן", "בְּדָא.", "אָמַר", "לוֹן", "אִיתָא", "חָמֵי", "לֹן.", "נְפַק", "בְּעֵי", "מֵיחְמַיָיא", "לוֹן", "וְלָא", "חַכִּים", "בְּהֵיידָא."]
def paragraph7 : List String := ["מִכְּלָל", "דִּפְלִיגָא.", "וַאֲפִילוּ", "תֵימַר", "לֵית", "הוּא", "פְלִיגָא", "מְחִילוֹת", "הָיוּ", "וְנִגְנְזוּ.", "הָדָא", "הִיא", "דִּכְתִיב", "גָּדַר", "דַּרְכִּיי", "בְגָזִית", "נְתִיבוֹתַיי", "עִוָּה."]

def words : List String := paragraph6 ++ paragraph7
abbrev show1614 (existed hidden : Bool) := existed && !hidden

theorem textualCase (e h : Bool) :
    ((words.drop 39).take 7 = ["נְפַק", "בְּעֵי", "מֵיחְמַיָיא", "לוֹן", "וְלָא", "חַכִּים", "בְּהֵיידָא."] ∧
     (words.drop 53).take 3 = ["מְחִילוֹת", "הָיוּ", "וְנִגְנְזוּ."]) ∧
    ((e = true ∧ show1614 e h = false) ↔ e = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem consequence  :
    ((words.drop 46).take 10 = ["מִכְּלָל", "דִּפְלִיגָא.", "וַאֲפִילוּ", "תֵימַר", "לֵית", "הוּא", "פְלִיגָא", "מְחִילוֹת", "הָיוּ", "וְנִגְנְזוּ."]) ∧
    (show1614 true true = show1614 false false ∧ show1614 true false ≠ show1614 false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRouteThatCouldNotBeShownAgain
