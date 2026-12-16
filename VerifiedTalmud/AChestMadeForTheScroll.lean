import VerifiedTalmud.Catalog
/-! 9:2:4. For the chest and wrappings made for sacred use, the contrast is actual use before and after the scroll is placed in them. Model the closing distinction for objects originally made for ordinary use. Do not decide the earlier question about the building beyond this analogy. -/
namespace Talmud.AChestMadeForTheScroll
open Catalog

def words : List String := ["דְּתַנִּינָן", "תַּמָּן.", "אֵין", "מוֹכְרִין", "בֵּית", "הַכְּנֶסֶת", "אֶלָּא", "עַל", "תְּנַאי.", "עַד", "כְּדוֹן", "שֶׁבְּנָיָיהּ", "לְשֵׁם", "כְּנֶסֶת.", "בְּנָיָיהּ", "לְשֵׁם", "חָצֵר", "וְהִקְדִּישָׁהּ", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "קוֹנָם", "לְבַיִת", "זֶה", "שֶׁאֵינִי", "נִכְנָס.", "וְנַעֲשָׂה", "בֵית", "הַכְּנֶסֶת.", "הָדָא", "אָמְרָהּ.", "שֶׁבְּנָיָיהּ", "לְשֵׁם", "חָצֵר", "וְהִקְדִּישָׁהּ", "מַהוּ.", "אֵימָתַי", "הִיא", "קְדוֹשָׁה.", "מִיַּד", "אוֹ", "בִשְׁעַת", "תַּשְׁמִישׁ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הָעוֹשֶׂה", "תֵיבָה", "לְשֵׁם", "סֵפֶר", "וּמִטְפָּחוֹת", "לְשֵׁם", "סֵפֶר.", "עַד", "שֶׁלֹּא", "נִשְׁתַּמֵּשׁ", "בָּהֶן", "סֵפֶר", "מוּתָּר", "לְהִשְׁתַּמֵּשׁ", "בָּהֶן", "הֶדְיוֹט.", "מִשֶׁנִּשְׁתַּמֵּשׁ", "בָּהֶן", "סֵפֶר", "אָסוּר", "לְהִשְׁתַּמֵּשׁ", "בָּהֶן", "הֶדְיוֹט.", "וּמַה", "אֵילּוּ", "שֶׁנַּעֲשׂוּ", "לְשֵׁם", "סֵפֶר", "אֵינָן", "קְדוֹשׁוֹת", "אֶלָּא", "בִשְׁעַת", "תַּשְׁמִישׁ.", "זוֹ", "שֶׁבְּנָיָיהּ", "לְשֵׁם", "חָצֵר", "לֹא", "כָּל", "שֶׁכֵּן.", "אֵילּוּ", "עֲשָׂאָן", "לְשֵׁם", "חוּלִין", "וְהִקְדִּישָן", "קָדְשׁוּ."]

abbrev restricted1136 (original sacredUse dedicated : Bool) := if original then sacredUse else dedicated

theorem textualCase (d : Bool) :
    ((words.drop 47).take 7 = ["הָעוֹשֶׂה", "תֵיבָה", "לְשֵׁם", "סֵפֶר", "וּמִטְפָּחוֹת", "לְשֵׁם", "סֵפֶר."] ∧
     (words.drop 54).take 16 = ["עַד", "שֶׁלֹּא", "נִשְׁתַּמֵּשׁ", "בָּהֶן", "סֵפֶר", "מוּתָּר", "לְהִשְׁתַּמֵּשׁ", "בָּהֶן", "הֶדְיוֹט.", "מִשֶׁנִּשְׁתַּמֵּשׁ", "בָּהֶן", "סֵפֶר", "אָסוּר", "לְהִשְׁתַּמֵּשׁ", "בָּהֶן", "הֶדְיוֹט."]) ∧
    (restricted1136 true false d = false ∧ restricted1136 true true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (u : Bool) :
    ((words.drop 70).take 10 = ["וּמַה", "אֵילּוּ", "שֶׁנַּעֲשׂוּ", "לְשֵׁם", "סֵפֶר", "אֵינָן", "קְדוֹשׁוֹת", "אֶלָּא", "בִשְׁעַת", "תַּשְׁמִישׁ."] ∧
     (words.drop 87).take 6 = ["אֵילּוּ", "עֲשָׂאָן", "לְשֵׁם", "חוּלִין", "וְהִקְדִּישָן", "קָדְשׁוּ."]) ∧
    (restricted1136 false u true ≠ restricted1136 true u true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AChestMadeForTheScroll
