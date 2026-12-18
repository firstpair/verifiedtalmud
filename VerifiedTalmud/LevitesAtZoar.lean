import VerifiedTalmud.Catalog
/-! 16:9:1. Levites at Zoar; the flag says whether the innkeeper testified. His widow remarried. -/
namespace Talmud.LevitesAtZoar
open Catalog

def words : List String := ["משנה:", "אָמְרוּ", "לוֹ", "מַעֲשֶׂה", "בִּבְנֵי", "לֵוִי", "שֶׁהָלְכוּ", "לְצוֹעַר", "עִיר", "הַתְּמָרִים", "וְחָלָה", "אֶחָד", "מֵהֶם", "בַּדֶּרֶךְ", "וְהִנִּיחוּהוּ", "בַפּוּנְדָּק", "וּבַחֲזָרָתָם", "אָמְרוּ", "לַפּוּנדָקִית", "אַיּוֹ", "חֲבֵירֵינוּ", "נוֹמַת", "לָהֶם", "מֵת", "וּקְבַרְתִּיו", "וְהִשִּׂיאוּ", "אֶת", "אִשְׁתּוֹ.", "אָמְרוּ", "לוֹ", "וְלֹא", "תְהֵא", "כֹהֶנֶת", "כַּפּוּנְדָקִית.", "אָמַר", "לָהֶן", "לִכְשֶׁתְּהֵא", "הַפּוּנדָקִית", "נֶאֱמֶנֶת.", "וְהַפּוּנדָקִית", "הוֹצִיאָה", "לָהֶן", "מַקְלֹו", "וְתַרְמִילוֹ", "וְסֵפֶר", "תּוֹרָה", "שֶׁהָיָה", "בְיָדוֹ."]

abbrev believed2829 (innkeeper : Bool) : Bool := innkeeper

theorem textualCase  :
    ((words.drop 1).take 9 = ["אָמְרוּ", "לוֹ", "מַעֲשֶׂה", "בִּבְנֵי", "לֵוִי", "שֶׁהָלְכוּ", "לְצוֹעַר", "עִיר", "הַתְּמָרִים"]) ∧
    (believed2829 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 3 = ["וְהִשִּׂיאוּ", "אֶת", "אִשְׁתּוֹ."]) ∧
    (believed2829 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevitesAtZoar
