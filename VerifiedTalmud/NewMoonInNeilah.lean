import VerifiedTalmud.Catalog
/-! 4:1:26–27. Rabbi Yehoshua ben Levi says it is, though the Sabbath has no Neʿilah. The first flag marks the Sabbath falling on that day, the second a day that has Neʿilah. Rebbi Isaac bar Naḥman, who transmits it, has no catalog entry; Rabbi Simon transmits the parallel rule for Ḥanukkah. Rabbi Zeʿira says in the thanksgiving blessing (18th), Rabbi Abba bar Mamal in the Temple service blessing (17th), Rabbi Avina as a fourth blessing; practice followed the fourth blessing. -/
namespace Talmud.NewMoonInNeilah
open Catalog

def paragraph26 : List String := ["רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "יוֹם", "הַכִּיפּוּרִים", "שֶׁחָל", "לִהְיוֹת", "בְּשַׁבָּת", "אַף", "עַל", "פִּי", "שֶׁאֵין", "נְעִילָה", "בְּשַׁבָּת", "מַזְכִּיר", "שֶׁל", "שַׁבָּת", "בִּנְעִילָה.", "אוֹסְפוּן", "עָלֵיהּ", "רֹאשׁ", "חֹדֶשׁ", "שֶׁחָל", "לִהְיוֹת", "בְּתַעֲנִית", "צִיבּוּר", "אַף", "עַל", "פִּי", "שֶׁאֵין", "נְעִילָה", "בְּרֹאשׁ", "חֹדֶשׁ", "מַזְכִּיר", "שֶׁל", "רֹאשׁ", "חֹדֶשׁ", "בִּנְעִילָה.", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "שַׁבָּת", "שֶׁחָלָה", "לִהְיוֹת", "בַּחֲנוּכָּה", "אַף", "עַל", "פִּי", "שֶׁאֵין", "מוּסָף", "בַּחֲנוּכָּה", "מַזְכִּיר", "שֶׁל", "חֲנוּכָּה", "בְמוּסָף.", "אוֹסְפוּן", "עָלָהּ", "רֹאשׁ", "חֹדֶשׁ", "שֶׁחָל", "לִהְיוֹת", "בְּתוֹכָהּ", "אַף", "עַל", "פִּי", "שֶׁאֵין", "מוּסָף", "בַּחֲנוּכָּה", "מַזְכִּיר", "שֶׁל", "חֲנוּכָּה", "בְמוּסָף."]
def paragraph27 : List String := ["רֹאשׁ", "חֹדֶשׁ", "שֶׁחָל", "לִהְיוֹת", "בְּתַעֲנִית", "הֵיאַךְ", "מַזְכִּיר", "הוּא", "שֶׁל", "רֹאשׁ", "חֹדֶשׁ.", "רִבִּי", "זְעוֹרָא", "אָמַר", "בְּהוֹדָיָה.", "רִבִּי", "אַבָּא", "בַּר", "מָמָל", "אָמַר", "בַּעֲבוֹדָה.", "רִבִּי", "אֲבִינָא", "אָמַר", "אוֹמֵר", "בְּרָכָה", "רְבִיעִית.", "אָמַר", "רִבִּי", "אַבָּא", "מַה", "מָצִינוּ", "בְּכָל", "מָקוֹם", "אוֹמְרָהּ", "בְּרָכָה", "רְבִיעִית.", "אַף", "כַּאן", "אוֹמְרָהּ", "בְּרָכָה", "רְבִיעִית.", "וְכֵן", "נָפַק", "עֻבְדָּא", "כַּהֲדָא", "דְרִבִּי", "אַבָּא."]

def words : List String := paragraph26 ++ paragraph27
abbrev mentionInNeilah (dayFalls neilahDay : Bool) := dayFalls && neilahDay
abbrev avodahBlessing : Nat := 17
abbrev hodayahBlessing : Nat := 18
abbrev fourthBlessing : Nat := 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 4 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "יוֹם"]) else
  if p = «rabbi-simon» then decide ((words.drop 44).take 3 = ["רִבִּי", "סִימוֹן", "בְּשֵׁם"]) else
  if p = «rav-zera» then decide ((words.drop 93).take 3 = ["רִבִּי", "זְעוֹרָא", "אָמַר"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 97).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "מָמָל"]) else
  if p = «rabbi-avina» then decide ((words.drop 103).take 3 = ["רִבִּי", "אֲבִינָא", "אָמַר"]) else
  false

theorem textualCase (s n : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 20).take 4 = ["מַזְכִּיר", "שֶׁל", "שַׁבָּת", "בִּנְעִילָה."]) ∧
    (mentionInNeilah s n = true ↔ (s = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 93).take 4 = ["רִבִּי", "זְעוֹרָא", "אָמַר", "בְּהוֹדָיָה."]) ∧
    (avodahBlessing + 1 = hodayahBlessing ∧ fourthBlessing < avodahBlessing) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewMoonInNeilah
