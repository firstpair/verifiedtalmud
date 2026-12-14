import VerifiedTalmud.Catalog
/-! 1:1:12–13. Rabbi Bibi in the name of Rabbi Reuben says God’s seal is emet. Resh Lakish: alef is first of the twenty-two letters, mem in the middle, tav last. Rabbi Ammi teaches that an expert who imposed his ruling has a valid judgment. The first flag marks an expert judge, the second the parties’ consent. Rabbi Abba and Rabbi Yitzḥak are not modeled because the catalog has several of each name. -/
namespace Talmud.SealOfTruth
open Catalog

def paragraph12 : List String := ["מָהוּ", "חוֹתָמוֹ", "שֶׁלְהַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "רִבִּי", "בֵּיבַי", "בְשֵׁם", "רִבִּי", "רְאוּבֵן.", "אֱמֶת.", "מָהוּ", "אֱמֶת.", "אָמַר", "רִבִּי", "בּוּן.", "שֶׁהוּא", "אֱלֹהִים", "חַיִּים", "וּמֶלֶךְ", "עוֹלָם.", "אָמַר", "רֵישׁ", "לָקִישׁ.", "אָלֶ״ף", "רֵישֵׁיהּ", "דְּאַלְפָא", "בֵיטָא.", "מֵ׳ם", "בְּאֶמְצָעִיתָהּ.", "תָּי׳ו", "בְּסוֹפָהּ.", "לוֹמַר", "אֲנִי", "יי", "רִאשׁוֹן", "שֶׁלֹּא", "קִיבַּלְתִּי", "מֵאַחֵר.", "וּמִבַּלְעָדַי", "אֵין", "אֱלֹהִים", "שֶׁאֵין", "לִי", "שׁוּתָף.", "וְאֶת", "אַחֲרוֹנִים", "אֲנִי", "הוּא.", "שֶׁאֵינִי", "עָתִיד", "לְמוֹסְרָהּ", "לְאַחֵר."]
def paragraph13 : List String := ["רִבִּי", "בָּא", "וְרִבִּי", "בִנְיָמִן", "בַּר", "יֶפֶת", "הֲווּ", "דַיְינִין", "קוֹמֵי", "רִבִּי", "יִצְחָק", "וּנְפַק", "דִּינָא", "עִם", "רִבִּי", "בִנְיָמִן.", "אֲתַא", "רִבִּי", "בָּא", "בָּעְי", "מִיטְרוֹף.", "עָל", "רִבִּי", "אִמִּי", "וַאֲלַף.", "מוּמְחֶה", "שֶׁכָּפַף", "וְדָן", "דִּינוֹ", "דִּין."]

def words : List String := paragraph12 ++ paragraph13
abbrev alephPos : Nat := 1
abbrev memPos : Nat := 13
abbrev tavPos : Nat := 22
abbrev judgmentStands (expert parties : Bool) := expert || parties

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 5).take 3 = ["רִבִּי", "בֵּיבַי", "בְשֵׁם"]) else
  if p = «rebbi-reuben» then decide ((words.drop 8).take 2 = ["רִבִּי", "רְאוּבֵן."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 2 = ["רֵישׁ", "לָקִישׁ."]) else
  if p = «rebbi-benjamin-bar-jephet» then decide ((words.drop 56).take 3 = ["בִנְיָמִן", "בַּר", "יֶפֶת"]) else
  if p = «rabbi-ammi» then decide ((words.drop 75).take 3 = ["רִבִּי", "אִמִּי", "וַאֲלַף."]) else
  false

theorem textualCase  :
    (inPassage «rav-bivi» = true ∧
     inPassage «rebbi-reuben» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 24).take 4 = ["אָלֶ״ף", "רֵישֵׁיהּ", "דְּאַלְפָא", "בֵיטָא."]) ∧
    (alephPos = 1 ∧ tavPos = 22 ∧ alephPos < memPos ∧ memPos < tavPos) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e p : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rebbi-reuben» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 78).take 5 = ["מוּמְחֶה", "שֶׁכָּפַף", "וְדָן", "דִּינוֹ", "דִּין."]) ∧
    (judgmentStands true p = true ∧ (judgmentStands e p = false ↔ (e = false ∧ p = false))) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.SealOfTruth
