import VerifiedTalmud.Catalog
/-! 1:2:39–40. Approaching the court, removing the shoe from the right foot, spitting and the declaration from Deuteronomy 25:9. The minor states three refusals before the two named witnesses. -/
namespace Talmud.EarlyHalitzahAndRefusalDeeds
open Catalog

def paragraph39 : List String := ["תַּנֵּי.", "בָּרִאשׁוֹנָה", "הָיוּ", "כוֹתְבִין", "שִׁטְרֵי", "חֲלִיצָה.", "בְּמוֹתָב", "פְּלוֹנִי", "וּפְלוֹנִי", "חָלְצָה", "פְלָנִית", "בַּת", "פְלוֹנִי", "לִפְלוֹנִי", "בַּר", "פְּלוֹנִי", "בְּפָנֵינוּ.", "דְּקָרְבַת", "לְקַדְמָנָא", "וְשָׁרַת", "סְיֵנֵיהּ", "מֵעִילוֹי", "רִיגְלֵיהּ", "דִּימִינָא", "וְרָקַת", "קַדְמָנָא", "רוֹקָא", "דְמִיתְחֲזֵי", "לָנָא", "עַל", "אַרְעָא", "וְאָמְרָת", "כָּכָה", "יֵעָשֶׂה", "לָאִישׁ", "אֲשֶׁר", "לֹא", "יִבְנֶה", "אֶת", "בֵּית", "אָחִיו."]
def paragraph40 : List String := ["תַּנֵּי.", "בָּרִאשׁוֹנָה", "הָיוּ", "כוֹתְבִין", "שִׁטְרֵי", "מֵיאוּנִין.", "בְּמַעֲמַד", "פְּלוֹנִי", "וּפְלוֹנִי", "מִיאֲנָה", "פְּלָנִית", "בַּת", "פְּלוֹנִי", "בִפְלוֹנִי", "בַר", "פְּלוֹנִי", "בְּפָנֵינוּ.", "לָא", "רְעִינָא", "בֵיהּ", "לָא", "שְׁוִייהֲנָא", "לֵיהּ", "לָא", "צְבִינָא", "לְהִיתְנַסְּבָא", "לֵיהּ."]

def words : List String := paragraph39 ++ paragraph40
abbrev halitzahActs2344 : List String := ["approached","removed the right shoe","spat","declared"]
abbrev refusalClauses2344 : List String := ["I do not like him","I do not want to stay with him","I do not agree to marry him"]

theorem textualCase  :
    ((words.drop 17).take 10 = ["דְּקָרְבַת", "לְקַדְמָנָא", "וְשָׁרַת", "סְיֵנֵיהּ", "מֵעִילוֹי", "רִיגְלֵיהּ", "דִּימִינָא", "וְרָקַת", "קַדְמָנָא", "רוֹקָא"]) ∧
    (halitzahActs2344.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 58).take 10 = ["לָא", "רְעִינָא", "בֵיהּ", "לָא", "שְׁוִייהֲנָא", "לֵיהּ", "לָא", "צְבִינָא", "לְהִיתְנַסְּבָא", "לֵיהּ."]) ∧
    (refusalClauses2344.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EarlyHalitzahAndRefusalDeeds
