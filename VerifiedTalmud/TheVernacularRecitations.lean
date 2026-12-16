import VerifiedTalmud.Catalog
/-! 7:1:1. Five recitations precede the two oath formulas. Grace follows prayer. The witness and deposit oaths are counted separately within the seven entries. -/
namespace Talmud.TheVernacularRecitations
open Catalog

def words : List String := ["משנה:", "אֵילּוּ", "נֶאֱמָרִין", "בִּלְשׁוֹנָם.", "פָּרָשַׁת", "סוֹטָה", "וּוִידּוּי", "מַעֲשֵׂר", "וְקִרְיַת", "שְׁמַע", "וּתְפִילָּה", "וּבִרְכַּת", "הַמָּזוֹן", "וּשְׁבוּעַת", "הָעֵדוּת", "וּשְׁבוּעַת", "הַפִּיקָּדוֹן."]

abbrev recitals512 := ["sotah","tithes","Shema","prayer","grace","witness oath","deposit oath"]

theorem textualCase  :
    ((words.drop 1).take 3 = ["אֵילּוּ", "נֶאֱמָרִין", "בִּלְשׁוֹנָם."] ∧
     (words.drop 4).take 9 = ["פָּרָשַׁת", "סוֹטָה", "וּוִידּוּי", "מַעֲשֵׂר", "וְקִרְיַת", "שְׁמַע", "וּתְפִילָּה", "וּבִרְכַּת", "הַמָּזוֹן"]) ∧
    (recitals512.take 5 = ["sotah","tithes","Shema","prayer","grace"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["וּשְׁבוּעַת", "הָעֵדוּת", "וּשְׁבוּעַת", "הַפִּיקָּדוֹן."]) ∧
    (recitals512.length = 7 ∧ recitals512.drop 5 = ["witness oath","deposit oath"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheVernacularRecitations
