import VerifiedTalmud.Catalog
/-! 4:3:12. Count the prefixed preposition, excluding the initial unprefixed form. The last coordinated petition precedes the two uses of fire. The image of a wall of fire follows them. -/
namespace Talmud.AhaAvPrayer
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אָחָא", "בַּר", "יִצְחָק", "בְּשֵׁם", "רִבִּי", "[הוּנָא", "רַבָּא]", "דְצִיפּוֹרִין", "יָחִיד", "בְּתִשְׁעָה", "בְּאַב", "צָרִיךְ", "לְהַזְכִּיר", "מֵעֵין", "הַמְּאוֹרָע.", "מַהוּ", "אוֹמֵר.", "רַחֵם", "יי", "אֱלֹהֵינוּ", "בְּרַחֲמֶיךָ", "הָרַבִּים", "וּבַחֲסָדֶיךָ", "הַנֶּאֱמָנִים", "עָלֵינוּ", "וְעַל", "עַמְּךָ", "יִשְׂרָאֵל", "וְעַל", "יְרוּשָׁלַםִ", "עִירָךְ", "וְעַל", "צִיּוֹן", "מִשְׁכַּן", "כְּבוֹדָךְ", "וְעַל", "הָעִיר", "הָאֲבֵילָה", "וְהַחֲרֵיבָה", "וְהֶהָרוּסָה", "וְהַשּׁוֹמְמָה", "הַנְּתוּנָה", "בְיַד", "זָרִים", "הָרְמוּסָה", "בְיַד", "עָרִיצִים", "וַיִּירָשׁוּהָ", "לִגְיוֹנוֹת", "וַיְּחַלְלוּהָ", "עוֹבְדֵּי", "פְסִילִים", "וּלְיִשְׂרָאֵל", "עַמָּךְ", "נָתַתָּהּ", "נַחֲלָה", "וּלְזֶרַע", "יְשׁוּרוּן", "יְרוּשָׁה", "הוֹרַשְׁתָּהּ", "כִּי", "בְאֵשׁ", "הֵיצַתָּהּ", "וּבָאֵשׁ", "אַתָּה", "עָתִיד", "לִבְנוֹתָהּ", "כָּאָמוּר", "וַאֲנִי", "אֶהְיֶה", "לָהּ", "נְאֻם", "יי", "חוֹמַת", "אֵשׁ", "סָבִיב", "וּלְכָבוֹד", "אֶהְיֶה", "בְּתוֹכָהּ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 27).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rebbi-aha-b-isaac» then decide ((words.drop 2).take 1 = ["אָחָא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-aha-b-isaac» = true ∧
     (words.drop 26).take 13 = ["עָלֵינוּ", "וְעַל", "עַמְּךָ", "יִשְׂרָאֵל", "וְעַל", "יְרוּשָׁלַםִ", "עִירָךְ", "וְעַל", "צִיּוֹן", "מִשְׁכַּן", "כְּבוֹדָךְ", "וְעַל", "הָעִיר"]) ∧
    (hits.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-aha-b-isaac» = true ∧
     (words.drop 37).take 2 = ["וְעַל", "הָעִיר"] ∧
     (words.drop 62).take 7 = ["כִּי", "בְאֵשׁ", "הֵיצַתָּהּ", "וּבָאֵשׁ", "אַתָּה", "עָתִיד", "לִבְנוֹתָהּ"] ∧
     (words.drop 75).take 3 = ["חוֹמַת", "אֵשׁ", "סָבִיב"]) ∧
    (hits.getLast?.getD 0 < 63 ∧ 63 < 65 ∧ 65 < 75) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhaAvPrayer
