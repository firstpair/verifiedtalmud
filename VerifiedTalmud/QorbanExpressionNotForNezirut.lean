import VerifiedTalmud.Catalog
/-! 2:1:3. The flags mark a nazirite vow, the word qorban and the word nazir. Every expression serves for nezirut except qorban. Every expression serves for qorban except nezirut. -/
namespace Talmud.QorbanExpressionNotForNezirut
open Catalog

def words : List String := ["כָּל", "הַלְּשׁוֹנוֹת", "מְשַׁמְּשִׁין", "לְשׁוֹן", "נְזִירוּת", "חוּץ", "מִלְּשׁוֹן", "קָרְבָּן.", "כָּל", "הַלְּשׁוֹנוֹת", "מְשַׁמְּשִׁין", "לְשׁוֹן", "קָרְבָּן", "חוּץ", "מִלְּשׁוֹן", "נְזִירוּת.", "אָמַר", "לָאֶשְׁכֹּל.", "[כָּלוּי]", "אֲנִי", "מִמְּךָ.", "פָּרוּשׁ", "אֲנִי", "מִמְּךָ.", "מָנוּעַ", "אֲנִי", "מִמֶּנּוּ.", "הֲרֵינִי", "נָזִיר", "מִמֶּנּוּ.", "הֲרֵי", "זֶה", "נָזִיר.", "הֲרֵי", "עָלַי", "קָרְבָּן.", "לֹא", "אֲסָרוֹ", "עָלָיו", "אֶלָּא", "לְשֵׁם", "קָרְבָּן.", "אָמַר", "לַכִּכָּר.", "כָּלוּי", "אֲנִי", "מִמֶּנּוּ.", "פָּרוּשׁ", "אֲנִי", "מִמֶּנּוּ.", "מָנוּעַ", "אֲנִי", "מִמֶנּוּ.", "הֲרֵי", "הוּא", "עָלַי", "קָרְבָּן.", "לֹא", "אֲסָרוֹ", "עָלָיו", "אֶלָּא", "לְשֵׁם", "קָרְבָּן.", "הֲרֵינִי", "נָזִיר", "מִמֶּנּוּ.", "הֲרֵי", "הוּא", "נָזִיר.", "אָהֵן", "מָנוּעִ", "מְשַׁמֵּשׁ", "לְשׁוֹן", "נְזִירוּת", "וּלְשׁוֹן", "קָרְבָּן.", "אָהֵן", "אֶשְׁכּוֹל", "אִית", "בֵּיהּ", "נְזִירוּת", "וְאִית", "בֵּיהּ", "קָרְבָּן.", "אָמַר", "לָאֶשְׁכּוֹל.", "כָּלוּי", "אֲנִי", "מִמֶּנּוּ.", "בָּא", "לְאוֹכְלוֹ", "אוֹמֵר", "לוֹ.", "לְדָמִים", "קָדוֹשׁ.", "פריו", "וּבָא", "לְאוֹכְלוֹ", "אוֹמֵר", "לוֹ.", "לֹא", "נָזִיר", "אַתָּה."]

abbrev usable (forNazirut isQorbanWord isNazirWord : Bool) : Bool := if forNazirut then !isQorbanWord else !isNazirWord

theorem textualCase  :
    ((words.drop 0).take 7 = ["כָּל", "הַלְּשׁוֹנוֹת", "מְשַׁמְּשִׁין", "לְשׁוֹן", "נְזִירוּת", "חוּץ", "מִלְּשׁוֹן"]) ∧
    (usable true true false = false ∧ usable true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["כָּל", "הַלְּשׁוֹנוֹת", "מְשַׁמְּשִׁין", "לְשׁוֹן", "קָרְבָּן", "חוּץ", "מִלְּשׁוֹן"]) ∧
    (usable false false true = false ∧ usable false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QorbanExpressionNotForNezirut
