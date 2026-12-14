import VerifiedTalmud.Catalog
/-! 3:5:3. A true flag means he married her by the appointed day. Otherwise the formula leaves him no claim on her. Rabbi Meir requires a condition to be stated both ways. The flags mark a doubled statement and whether doubling is required. -/
namespace Talmud.BetrothalConditionFormula
open Catalog

def words : List String := ["רִבִּי", "יוּדָה", "בֶּן", "שָׁלוֹם", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "יָרְדוּ", "לְסִימְפּוֹן", "בְּשִׁיטַּת", "רִבִּי", "מֵאִיר", "דְּקִידּוּשִׁין.", "רִבִּי", "יִרְמְיָה", "רִבִּי", "חִינְנָא", "חֲבֵרֵהּ", "דְּרַבָּנִן", "בָּעֵי.", "וְלָמָּה", "כְרִבִּי", "מֵאִיר.", "וַאֲפִילוּ", "כְרַבָּנִן.", "לֵית", "כֵּן.", "אָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "סֶדֶר", "סִימְפּוֹן", "כָּךְ", "הוּא.", "אֲנָא", "פְלוֹנִי", "בַּר", "פְּלוֹנִי", "מְקַדֵּשׁ", "אוֹתָךְ.", "אַתְּ", "פְּלוֹנִית", "בַּת", "פַּלָּן", "עַל", "מְנָת", "מִיתֵּן", "לִיךְ", "מִקְּמַת", "פַּלָּן", "וּמִיכְנְסִינִיךְ", "בְּיוֹם", "פְּלוֹנִי.", "אִין", "אֲתַא", "יוֹם", "פַּלָּן", "וְלָא", "כְנַסְתִּיךְ.", "לָא", "יְהַוֵּי", "לִי", "עָלַיִיךְ", "כְּלוּם.", "וְיֵימַר.", "עַל", "מְנָת.", "שֶׁלֹּא", "יַכְפִּיל", "תְּנָייוֹ.", "אִילּוּ", "לֹא", "כָפַל", "תְּנָייוֹ", "מִי", "עֲקַר", "קִידּוּשָׁיו.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "בְּכָל", "אֲתַר", "אִית", "לֵיהּ", "לְרִבִּי", "מֵאִיר.", "מִמַּשְׁמַע", "לָאו", "אַתְּ", "שׁוֹמֵעַ", "הֵין.", "וְהָכָא", "לֵית", "לֵיהּ.", "אָמַר", "רִבִּי", "מַתַּנְיָיה.", "עַל", "שֵׁם", "חוֹמֶר", "הוּא", "בָעֲרָיוֹת."]

abbrev claim (married : Bool) := married

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 5).take 3 = ["יוּדָה", "בֶּן", "פָּזִי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-meir» then decide ((words.drop 15).take 1 = ["מֵאִיר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 18).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 33).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 60).take 11 = ["אִין", "אֲתַא", "יוֹם", "פַּלָּן", "וְלָא", "כְנַסְתִּיךְ.", "לָא", "יְהַוֵּי", "לִי", "עָלַיִיךְ", "כְּלוּם."]) ∧
    (claim m = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 24).take 5 = ["וְלָמָּה", "כְרִבִּי", "מֵאִיר.", "וַאֲפִילוּ", "כְרַבָּנִן."]) ∧
    ((d || !r) = true ↔ (r = true → d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.BetrothalConditionFormula
