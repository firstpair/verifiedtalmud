import VerifiedTalmud.Catalog
/-! 9:11:2. The first flag marks sexual misconduct, the second a lesser matter such as going out with uncovered hair. The verse includes the lesser matter as well. The flags mark divorce for misconduct and for some other matter. It teaches that a woman divorced for some other matter is forbidden to remarry her husband just as one divorced for misconduct. Beit Shammai and Rabbi Shila of Kefar Tamarta, who follows, have no catalog entry. -/
namespace Talmud.DivorceForUncoveredHair
open Catalog

def words : List String := ["הלכה:", "וְהָא", "תַנֵּי.", "בֵּית", "שַׁמַּי", "אוֹמְרִים.", "אֵין", "לִי", "אֶלָּא", "הַיּוֹצֵא", "מִשּׁוּם", "עֶרְוָה", "בִּלְבַד.", "וּמִנַּיִין", "הַיּוֹצְאָה", "וְרֹאשָׁהּ", "פָּרוּעַ", "צְדָדֶיהָ", "פְרוּמִין", "וּזְרוֹעוֹתֶיהָ", "חֲלוּצוֹת.", "תַּלמוּד", "לוֹמַר", "כִּי", "מָצָא", "בָהּ", "עֶרְוַת", "דָּבָר.", "מַה", "מְקַיְימִין", "דְּבֵית", "שַׁמַּי.", "שֶׁלֹּא", "תֹאמַר.", "הַיּוֹצֵא", "מִשּׁוּם", "עֶרְוָה", "אָסוּר.", "מִשּׁוּם", "דָּבָר", "אַחֵר", "מוּתֶּרֶת.", "אָמַר", "רִבִּי", "שִׁילָא", "דִכְפַר", "תָּמַרְתָּא.", "קִרְיָיא", "מַקְשֵׁי", "עַל", "דְּבֵית", "שַׁמַּי.", "לֹא", "יוּכַל", "בַּעֲלָהּ", "הָרִאשׁוֹן", "אֲשֶׁר", "שִׁלְּחָהּ", "לְשׁוּב", "לְקַחְתָּהּ.", "מַה", "אֲנָן", "מְקַיְימִין.", "אִם", "לְאוֹסְרָהּ", "עָלָיו", "כְּבָר", "הִיא", "אֲסוּרָה", "לוֹ.", "אֶלָּא", "כֵּן", "אֲנָן", "קַיָימִין.", "לִיתֵּן", "עָלָיו", "בְּלֹא", "תַעֲשֶׂה."]

abbrev grounds (erva otherMatter : Bool) := erva || otherMatter
abbrev forbiddenToHusband (erva otherMatter : Bool) := erva || otherMatter

theorem textualCase (m : Bool) :
    ((words.drop 6).take 6 = ["אֵין", "לִי", "אֶלָּא", "הַיּוֹצֵא", "מִשּׁוּם", "עֶרְוָה"]) ∧
    (grounds true m = true ∧ grounds false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 32).take 6 = ["שֶׁלֹּא", "תֹאמַר.", "הַיּוֹצֵא", "מִשּׁוּם", "עֶרְוָה", "אָסוּר."]) ∧
    (forbiddenToHusband false true = true ∧ forbiddenToHusband true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DivorceForUncoveredHair
