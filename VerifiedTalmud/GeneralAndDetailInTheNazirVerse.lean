import VerifiedTalmud.Catalog
/-! 6:1:5. It makes no difference: a general term followed by a detail is read as general-and-detail whether or not a second general term follows. Rebbi Yose here is the Amora; the project identifies him with Rabbi Yose bar Zevida, an assumption. To exclude leaves and tendrils from the nazir’s prohibition; the tradition in the name of Rabbi Eliezer reads the verse “anything made from the wine-vine” in the same context. -/
namespace Talmud.GeneralAndDetailInTheNazirVerse
open Catalog

def words : List String := ["וָכָא", "חַרְצָנִין", "וְזָגִין", "בִּכְלָל", "הָיוּ", "וְיָצְאוּ", "מִן", "הַכְּלָל.", "וִיחַלֵּקוּ", "וְלֹא", "יִצְטָרְפוּ.", "אֶלָּא", "תַּמָּן", "כְּלָל", "בְּמָקוֹם", "אֶחָד", "וּפְרָט", "בְּמָקוֹם", "אַחֵר.", "וָכָא", "כְּלָל", "וּפְרָט", "בְּמָקוֹם", "אֶחָד.", "וְהָא", "חֲבֵרַיָיא", "אָמְרֵי.", "לא", "שַׁנְיָיא.", "בֵּין", "כָּלַל", "וְאַחַר", "כָּךְ", "פִּרֵט", "בֵּין", "שֶׁפִּרֵט", "וְאַחַר", "כָּך", "כָּלַל.", "בֵּין", "שֶׁכָּלַל", "וְאַחַר", "כָּך", "כָּלַל", "וְאַחַר", "כָּך", "פִּרֵט.", "וָכָא", "כָּלַל", "וְאַחַר", "כָּךְ", "פִּרֵט.", "וְהָא", "רִבִּי", "יוֹסֵי", "אָמַר.", "לֹא", "שַׁנְיָיה.", "בֵּין", "כָּלַל", "וְאַחַר", "כָּךְ", "פִּרֵט", "וְאַחַר", "כָּךְ", "כָּלַל.", "כְּלָל", "וּפְרָט", "הוּא.", "תַּמָּן", "שֶׁלֹּא", "לְצוֹרֶךְ", "יָצְאוּ.", "וְלָמָּה", "יָצְאוּ.", "לְמָעֵט", "הֶעָלִים", "וְהַלּוּלָבִים.", "וְהָא", "תַנִּי", "מִשּׁוּם", "רִבִּי", "אֱלִיעֶזֶר.", "מִכָּל", "אֲשֶׁר", "יֵעָשֶׂה", "מִגֶּפֶן", "הַיַּיִן", "מֵחַרְצָנִים", "וְעַד", "זָג", "לֹא", "יֹאכֵל.", "אַף", "הֶעָלִים", "וְהַלּוּלָבִים", "בְּמַשְׁמַע.", "תַּמָּן", "לְצוֹרֶךְ", "נִכְלְלוּ.", "בְּרַם", "הָכָא", "שֶׁלֹּא", "לְצוֹרֶךְ", "נִכְלְלוּ.", "וְלָמָּה.", "לצירוכין."]

abbrev klalUFrat (generalFirst detailNext trailingGeneral : Bool) := generalFirst && detailNext
abbrev forbiddenToNazir (fromVine leafOrTendril : Bool) := fromVine && !leafOrTendril

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 81).take 2 = ["רִבִּי", "אֱלִיעֶזֶר."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 53).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 58).take 11 = ["בֵּין", "כָּלַל", "וְאַחַר", "כָּךְ", "פִּרֵט", "וְאַחַר", "כָּךְ", "כָּלַל.", "כְּלָל", "וּפְרָט", "הוּא."]) ∧
    (klalUFrat true true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 75).take 3 = ["לְמָעֵט", "הֶעָלִים", "וְהַלּוּלָבִים."]) ∧
    (forbiddenToNazir true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GeneralAndDetailInTheNazirVerse
