import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:5:28. Rabbi Abba answers the analogy to a festival. Every seven consecutive days contain exactly one day in the Shabbat residue class, whatever the starting day. A festival beginning after the seventh day can be absent from the entire week. That is the asymmetry in the objection to Rabbi Yehoshua ben Levi. -/
namespace Talmud.SevenDaysCannotMissShabbat
open Catalog

def words : List String := ["מִפְּנֵי", "שֶׁאָמְרוּ", "שַׁבָּת", "עוֹלָה", "וְאֵינָהּ", "מַפְסֶקֶת", "וְהָרְגָלִים", "מַפְסִיקִין", "וְאֵינָן", "עוֹלִין.", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "שֶׁהוּא", "מוּתָּר", "בְּתַשְׁמִישׁ", "הַמִּיטָּה.", "קָם", "רִבִּי", "יִרְמְיָה", "עִם", "רִבִּי", "יוּדָה", "בֵּירִבִּי", "סִימוֹן.", "אָמַר", "לֵיהּ.", "הָכֵין", "(מִן)", "[אָמְרִין]", "כָּל", "תַּלְמִידוֹי", "דְרִבִּי", "יוֹחָנָן.", "לָא", "שְׁמַע", "בַּר", "נַשׁ", "מִינֵּיהּ", "הָדָא", "מִילְּתָא", "אֶלָּא", "אָבוּךְ", "אָמַר", "לֵיהּ", "רִבִּי", "יַעֲקֹב.", "אִין", "דְּאִיתְאַמָרַת", "לָא", "אִיתְאַמָרַת", "אֶלָּא", "מִן", "אִילֵּין", "מִילַּיָיא", "דְּהָכֵין", "הָכֵין.", "מִילְּתְֵיהּ", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמְרָה.", "שֶׁהוּא", "אָסוּר", "בְּתַשְׁמִישׁ", "הַמִּיטָּה.", "דְּאָמַר", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "וַהֲלֹא", "אָמְרוּ.", "אֵין", "אֵבֶל", "בָּרֶגֶל.", "אֶלָּא", "שֶׁהָרַבִּים", "נוֹהֲגִין", "בּוֹ", "בְצִינְעָה.", "מָהוּ", "בְצִינְעָה.", "שֶׁהוּא", "אָסוּר", "בְּתַשְׁמִישׁ", "הַמִּיטָּה.", "הָתִיבוּן.", "הֲרֵי", "הָרֶגֶל", "הֲרֵי", "הוּא", "אָסוּר", "בְּתַשְׁמִישׁ", "הַמִּיטָּה", "וְאֵינוֹ", "עוֹלֶה.", "אַף", "הַשַּׁבָּת", "הוֹאִיל", "וְהִיא", "אֲסוּרָה", "בְתַשְׁמִישׁ", "הַמִּיטָּה", "לֹא", "תַעֲלֶה.", "אָמַר", "רִבִּי", "בָּא.", "אֶיפְשַׁר", "לְשִׁבְעָה", "בְלֹא", "רֶגֶל.", "אֲבָל", "אֵי", "אֶיפְשַׁר", "לְשִׁבְעָה", "בְלֹא", "שַׁבָּת."]

def withinWeek (start day : Nat) := start ≤ day ∧ day < start + 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 113).take 2 = ["רִבִּי", "בָּא."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 73).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 10).take 5 = ["רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 20).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rebbi-yehudah-b-rebbi-simon» then decide ((words.drop 23).take 4 = ["רִבִּי", "יוּדָה", "בֵּירִבִּי", "סִימוֹן."]) else
  if p = «jacob-sabbath-mourning» then decide ((words.drop 47).take 2 = ["רִבִּי", "יַעֲקֹב."]) else
  false

theorem textualCase (start : Nat) :
    (participant «rabbi-simon» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-yehudah-b-rebbi-simon» = true ∧
     participant «jacob-sabbath-mourning» = true) ∧
    ((inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 120).take 5 = ["אֵי", "אֶיפְשַׁר", "לְשִׁבְעָה", "בְלֹא", "שַׁבָּת."]) ∧
    (∃ day, (withinWeek start day ∧ day % 7 = 0) ∧ ∀ d, withinWeek start d ∧ d % 7 = 0 → d = day)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold withinWeek
  refine ⟨((start + 6) / 7) * 7, by omega, ?_⟩
  intro d h
  omega

theorem consequence (start festival : Nat) :
    (participant «rabbi-simon» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-yehudah-b-rebbi-simon» = true ∧
     participant «jacob-sabbath-mourning» = true) ∧
    ((inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 115).take 4 = ["אֶיפְשַׁר", "לְשִׁבְעָה", "בְלֹא", "רֶגֶל."]) ∧
    (start + 7 ≤ festival → ∀ day, withinWeek start day → day < festival)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold withinWeek
  omega

end Talmud.SevenDaysCannotMissShabbat
