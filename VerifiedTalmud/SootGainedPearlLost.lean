import VerifiedTalmud.Catalog
/-! 2:3:13–14. Count coins in the mouth, bread under the armpit, a dish under the bed, and a knife stuck in a citron or in a radish. What one gains by the risk is soot and what one may lose is a pearl. Rabbi Yonatan and Rabbi Shimon ben Lakish add sayings to the same effect. -/
namespace Talmud.SootGainedPearlLost
open Catalog

def paragraph13 : List String := ["אָמַר", "רִבִּי", "אִמִּי.", "צְרִיכִין", "אֲנָן", "חֲשָׁשִׁין", "עַל", "מַה", "דְבִרְיָיתָא", "חֲשָׁשִׁין.", "אֲסִיר", "לְמִיתַּן", "פְּרִיטִין", "גַּו", "פּוּמֵהּ.", "פִּיתָּתָא", "תְּחוֹת", "בֵּי", "שִׁיחְיָיא.", "תַּבְשִׁילָא", "תּותֵּי", "עַרְסָא.", "וּלְמִיצַּע", "סַכִֵּינָא", "גַּו", "אֵיטְרוֹגָא", "וְסַכִּינָא", "גַּו", "פּוּגְלָא.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "כָּל", "זִיעָה", "דְנַפְקָה", "מִבַּר", "נַשָּׁא", "סַם", "הַמָּוֶת", "הִיא", "חוּץ", "מִזִּיעַת", "הַפָּנִים."]
def paragraph14 : List String := ["אָמַר", "רִבִּי", "יַנַּאי.", "אִין", "קָטָה", "קָטָה", "שִׁיחוֹר.", "וְאִין", "אוֹבַד", "אוֹבַד", "מַרְגָּלִי.", "רִבִּי", "יוֹנָתָן", "כִּי", "הֲוָה", "בַּר", "נַשׁ", "שְׁאִיל", "לֵיהּ", "אֲמַר", "לֵיהּ.", "עַרְבָא", "דְּנַפְשָׁךְ", "אֲנָא.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אִילּוּ", "לְלוּדִין", "זַבִּינְתְּ", "גַּרְמָךְ", "זַבִּינְתָּה", "גַרְמָךְ", "בְּדָמִים", "יְתֵירִין.", "וָכָא", "בְדָמִין", "קְלִילִין."]

def words : List String := paragraph13 ++ paragraph14
abbrev worthRisk (gainIsSoot lossIsPearl : Bool) := !(gainIsSoot && lossIsPearl)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "אִמִּי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 31).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rabbi-yannai» then decide ((words.drop 45).take 3 = ["אָמַר", "רִבִּי", "יַנַּאי."]) else
  if p = «rabbi-yonatan» then decide ((words.drop 56).take 3 = ["רִבִּי", "יוֹנָתָן", "כִּי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 70).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (c b d e r : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 5 = ["אֲסִיר", "לְמִיתַּן", "פְּרִיטִין", "גַּו", "פּוּמֵהּ."]) ∧
    (c = 1 → b = 1 → d = 1 → e = 1 → r = 1 → c + b + d + e + r = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g l : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 52).take 4 = ["וְאִין", "אוֹבַד", "אוֹבַד", "מַרְגָּלִי."]) ∧
    (worthRisk g l = false ↔ g = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

end Talmud.SootGainedPearlLost
