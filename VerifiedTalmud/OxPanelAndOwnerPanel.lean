import VerifiedTalmud.Catalog
/-! 1:2:46–47. Rabbi Abbahu asks about a split procedure. On that proposal the three judges would need twenty more for the capital stage. Rabban Yoḥanan ben Zakkai’s reply to his students carries both the judicial inquiry and the panel size over to the ox. -/
namespace Talmud.OxPanelAndOwnerPanel
open Catalog

def paragraph46 : List String := ["דִּינֵי", "נְפָשׁוֹת", "בְּעֶשְׂרִים", "וּשְׁלשָׁה.", "רִבִּי", "אַבָּהוּ", "שָׁאַל.", "שׁוֹר", "הַנִּסְקַל", "כְּרִבִּי", "מֵאִיר", "מָהוּ", "לִיתֵּן", "הַכֶּסֶף", "בִּשְׁלֹשָׁה", "וְיִסָּקֵל", "בְּעֶשְׂרִים", "וּשְׁלֹשָׁה.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "שׁוֹר", "הַנִּסְקַל", "כּוּלּוֹ", "מָמוֹן", "הוּא", "וּגְזֵירַת", "הַכָּתוּב", "שֶׁיִּסָּקֵל."]
def paragraph47 : List String := ["אגנטוס", "הֵגֱמוֹן", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן", "בֶּן", "זַכַּאי.", "הַשּׁוֹר", "יִסָּקֵל", "וְגַם", "בְּעָלָיו", "יוּמָת.", "אָמַר", "לֵיהּ.", "שׁוּתָף", "לֵיסְטֵיס", "כְּלֵיסְטֵיס.", "וּכְשֶׁיָּצָא", "אָמְרוּ", "לוֹ", "תַלְמִידָיו.", "רִבִּי.", "לָזֶה", "דִחִיתָה", "בְקָנֶה.", "לָנוּ", "מָה", "אַתְּ", "מֵשִׁיב.", "אָמַר", "לָהֶן.", "כָּתוּב", "הַשּׁוֹר", "יִסָּקֵל", "וְגַם", "בְּעָלָיו", "יוּמָת.", "כְּמִיתַת", "הַבְּעָלִים", "כֵּן", "מִיתַת", "הַשּׁוֹר.", "הִקִּישׁ", "מִיתַת", "בְּעָלִים", "לְמִיתַת", "הַשּׁוֹר.", "מַה", "מִיתַת", "בְּעָלִים", "בִּדְרִישָׁה", "וַחֲקִירָה", "בְּעֶשְׂרִים", "וּשְׁלשָׁה.", "אַף", "מִיתַת", "הַשּׁוֹר", "בִּדְרִישָׁה", "וַחֲקִירָה", "בְּעֶשְׂרִים", "וּשְׁלשָׁה."]

def words : List String := paragraph46 ++ paragraph47
def panel (monetary : Bool) := if monetary then 3 else 23
def qualified (size : Nat) (examined : Bool) := decide (size = panel false) && examined

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 4).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["כְּרִבִּי", "מֵאִיר"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 35).take 4 = ["לְרִבִּי", "יוֹחָנָן", "בֶּן", "זַכַּאי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 20).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (extra : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 12).take 3 = ["לִיתֵּן", "הַכֶּסֶף", "בִּשְׁלֹשָׁה"] ∧
     (words.drop 15).take 3 = ["וְיִסָּקֵל", "בְּעֶשְׂרִים", "וּשְׁלֹשָׁה."] ∧
     (words.drop 69).take 5 = ["כְּמִיתַת", "הַבְּעָלִים", "כֵּן", "מִיתַת", "הַשּׁוֹר."]) ∧
    (panel true + extra = panel false ↔ extra = 20) := by
  refine ⟨by decide, ?_⟩
  change 3 + extra = 23 ↔ extra = 20
  omega

theorem consequence (examined : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 79).take 7 = ["מַה", "מִיתַת", "בְּעָלִים", "בִּדְרִישָׁה", "וַחֲקִירָה", "בְּעֶשְׂרִים", "וּשְׁלשָׁה."] ∧
     (words.drop 86).take 7 = ["אַף", "מִיתַת", "הַשּׁוֹר", "בִּדְרִישָׁה", "וַחֲקִירָה", "בְּעֶשְׂרִים", "וּשְׁלשָׁה."]) ∧
    (qualified (panel true) examined = false ∧ (qualified (panel false) examined = true ↔ examined = true)) := by
  refine ⟨by decide, ?_⟩
  cases examined <;> decide

end Talmud.OxPanelAndOwnerPanel
