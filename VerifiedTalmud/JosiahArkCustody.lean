import VerifiedTalmud.Catalog
/-! 6:1:6. Treat the warning as conditional on the Ark going into exile with the Levites. Restoration means returning it to its place. Compare the two histories with no return. The warning alone cannot distinguish concealment from exile. -/
namespace Talmud.JosiahArkCustody
open Catalog

def words : List String := ["מִשֶּׁנִּגְנַז", "הָאָרוֹן", "נִגְנַז", "עִמּוֹ", "צִנְצֶנֶּת", "הַמָּן", "וּצְלוֹחִית", "שֶׁמֶן", "הַמִּשְׁחָה", "וּמַקְלוֹ", "שֶׁלְאַהֲרוֹן", "וּפְרָחָיו", "וּשְׁקֵידָיו", "וְאַרְגָּז", "שֶׁהֵשִׁיבוּ", "פְלִשְׁתִּים", "אָשָׁם", "לֵאלֹהֵי", "יִשְׂרָאֵל.", "מִי", "גְנָזוֹ.", "יֹאשִׁיָּהוּ", "גְנָזוֹ.", "כֵּיוָן", "שֶׁרָאָה", "שֶׁכָּתוּב", "יוֹלֵךְ", "יְי", "אוֹתְךָ", "וְאֶת", "מַלְכְּךָ", "אֲשֶׁר", "תָּקִים", "עָלֶיךָ", "אֶל", "גּוֹי", "אֲשֶׁר", "לֹא", "יָדַעְתָּ", "אַתָּה", "וַאֲבֹתֶיךָ.", "עָמַד", "וּגְנָזוֹ.", "הָדָא", "הוּא", "דִכְתִיב", "וַיֹּאמֶר", "לַלְוִיִּם", "הַמְּבִינִים", "לְכָל", "יִשְׂרָאֵל", "הַקְּדוֹשִׁים", "לַיי", "תְּנוּ", "אֶת", "אֲרוֹן", "הַקּוֹדֶשׁ", "בַּבַּיִת", "אֲשֶׁר", "בָּנָה", "שְׁלֹמֹה", "בֶן", "דָּוִד", "מֶלֶךְ", "יִשְׂרָאֵל", "אֵין", "לָכֶם", "מַשָּׂא", "בַּכָּתֵף.", "אָמַר", "לָהֶן.", "אִם", "גּוֹלֶה", "הוּא", "עִמָּכֶם", "לְבָבֶל", "עוֹד", "אֵין", "אַתֶּם", "מַחֲזִירִין", "אוֹתוֹ", "לִמְקוֹמוֹ.", "אֶלָּא", "עַתָּה", "עִבְדוּ", "אֶת", "יְי", "אֱלֹהֵיכֶם", "וְאֵת", "עַמּוֹ", "יִשְׂרָאֵל."]

abbrev compatible (exiled restored : Bool) := exiled = true → restored = false

def inPassage (p : Person) : Bool :=
  if p = «josiah» then decide ((words.drop 21).take 1 = ["יֹאשִׁיָּהוּ"]) else
  if p = «aaron» then decide ((words.drop 10).take 1 = ["שֶׁלְאַהֲרוֹן"]) else
  if p = «king-solomon» then decide ((words.drop 60).take 1 = ["שְׁלֹמֹה"]) else
  if p = «king-david» then decide ((words.drop 62).take 1 = ["דָּוִד"]) else
  false

theorem textualCase (e r : Bool) :
    (inPassage «josiah» = true ∧
     inPassage «aaron» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 71).take 11 = ["אִם", "גּוֹלֶה", "הוּא", "עִמָּכֶם", "לְבָבֶל", "עוֹד", "אֵין", "אַתֶּם", "מַחֲזִירִין", "אוֹתוֹ", "לִמְקוֹמוֹ."]) ∧
    (¬ compatible e r ↔ (e && r) = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «josiah» = true ∧
     inPassage «aaron» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 41).take 2 = ["עָמַד", "וּגְנָזוֹ."]) ∧
    (compatible e false ∧ compatible (!e) false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.JosiahArkCustody
