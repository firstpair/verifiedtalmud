import VerifiedTalmud.Catalog
/-! 2:1:17. The count of six handbreadths to a cubit is an assumption of this model. Give each concern a weight. The text says impurity counted for more with them than bloodshed, after Rabbi Tzadok’s speech and the father’s words about the knife. -/
namespace Talmud.KnifeAndBloodshed
open Catalog

def words : List String := ["מַעֲשֶׂה", "בְאֶחָד", "שֶׁקָּדַם", "אֶת", "חֲבֵירוֹ", "בְּתוֹךְ", "אַרְבַּע", "אַמּוֹת", "שֶׁלְמִזְבֵּחַ.", "נָטַל", "חֲבֵירוּ", "אֶת", "הַסַּכִּין", "וּתְקָעָהּ", "בְּלִיבּוֹ.", "עָמַד", "לוֹ", "רִבִּי", "צַדּוֹק", "עַל", "מַעֲלוֹת", "הָאוּלָם.", "אָמַר", "לָהֵן.", "שְׁמָעוּנִי", "אַחַיי", "בֵית", "יִשְׂרָאֵל.", "כָּתוּב", "כִּי", "יִמָּצֵא", "חָלָל", "וגו׳.", "וְיָצְאוּ", "זְקֵינֶיךָ", "וְשׁוֹפְטֶיךָ.", "אָנוּ", "מֵאֵיכָן", "לָנוּ", "לָמוּד.", "מִן", "הַהֵיכָל", "מִן", "הָעֲזָרוֹת.", "שְׁרוֹן", "כָּל", "עַמָּא", "בַכְיָין.", "עַד", "דְּאִינּוּן", "עֲסִיקִין", "בִּבְכִיָיה", "נִכְנַס", "אָבִיו", "שֶׁלְאוֹתוֹ", "הַתִּינּוֹק.", "אָמַר", "לָהֶן.", "אֲנִי", "כַפָּרַתְכֶם.", "אַדַּיִין", "הַתִּינּוֹק", "מְפַרְפֵּר", "וְלֹא", "נִיטְמָאת", "הַסַּכִּין.", "מְלַמֵּד", "שֶׁהָיְתָה", "טוּמְאָה", "קָשָׁה", "לָהֶן", "מִשְּׁפִיכוּת", "דָּמִים.", "לִגְנַיי."]

def weighs (impurity bloodshed : Nat) := bloodshed < impurity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tzadok-(i)» then decide ((words.drop 18).take 1 = ["צַדּוֹק"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabbi-tzadok-(i)» = true ∧
     (words.drop 0).take 9 = ["מַעֲשֶׂה", "בְאֶחָד", "שֶׁקָּדַם", "אֶת", "חֲבֵירוֹ", "בְּתוֹךְ", "אַרְבַּע", "אַמּוֹת", "שֶׁלְמִזְבֵּחַ."]) ∧
    (c = 4 → c * 6 = 24) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i b : Nat) :
    (inPassage «rabbi-tzadok-(i)» = true ∧
     (words.drop 66).take 7 = ["מְלַמֵּד", "שֶׁהָיְתָה", "טוּמְאָה", "קָשָׁה", "לָהֶן", "מִשְּׁפִיכוּת", "דָּמִים."]) ∧
    (b < i → weighs i b) := by
  refine ⟨by decide, ?_⟩
  unfold weighs
  omega

end Talmud.KnifeAndBloodshed
