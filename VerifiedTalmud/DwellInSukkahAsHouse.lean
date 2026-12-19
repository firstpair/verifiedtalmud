import VerifiedTalmud.Catalog
/-! 2:10:1–2. Permanent. Reside. -/
namespace Talmud.DwellInSukkahAsHouse
open Catalog

def paragraph1 : List String := ["משנה:", "כָּל", "שִׁבְעַת", "הַיָּמִים", "עוֹשֶׂה", "אָדָם", "סוּכָּתוֹ", "קֶבַע", "וְאֶת", "בֵּיתוֹ", "עֲרַאי", ".", "יָרְדוּ", "גְשָׁמִים", "מֵאֵימָתַי", "מוּתָּר", "לְפַנּוֹת", "מִשֶּׁתִּסְרַח", "הַמִּקְפָּה.", "מוֹשְׁלִין", "אוֹתוֹ", "מָשָׁל", "לְמָה", "הַדָּבָר", "דּוֹמֶה", "לְעֶבֶד", "שֶׁבָּא", "לִמְזוֹג", "כּוֹס", "לְקוֹנוֹ", "וְשָׁפַךְ", "הַקִּיתוֹן", "עַל", "פָּנָיו:"]
def paragraph2 : List String := ["הלכה:", "כָּתוּב", "בַּסּוּכּוֹת", "תֵּשְׁבוּ.", "וְאֵין", "תֵּשְׁבוּ", "אֶלָּא", "תָדוּרוּ.", "כְּמַה", "דְאַתְּ", "אָמַר", "וִירִשְׁתֶּם", "אוֹתָהּ", "וִישַׁבְתֶּם", "בָּהּ.", "שֶׁיְּהֵא", "אוֹכֵל", "בַּסּוּכָּה", "וּמְטַיֵיל", "בַּסּוּכָּה", "וּמַעֲלֶה", "כֵלָיו", "לַסּוּכָּה."]

def words : List String := paragraph1 ++ paragraph2
abbrev permanent5646 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["כָּל", "שִׁבְעַת", "הַיָּמִים", "עוֹשֶׂה", "אָדָם", "סוּכָּתוֹ", "קֶבַע"]) ∧
    (permanent5646 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 4 = ["וְאֵין", "תֵּשְׁבוּ", "אֶלָּא", "תָדוּרוּ."]) ∧
    (permanent5646 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DwellInSukkahAsHouse
