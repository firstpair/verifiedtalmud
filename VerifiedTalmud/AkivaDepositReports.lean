import VerifiedTalmud.Catalog
/-! 3:9:2. The count includes the rule and two rulings. It excludes the differently prefixed mention of Rabbi Akiva in the witness discussion. Locate the three alignments and verify that the witness qualification intervenes between the two decisions. -/
namespace Talmud.AkivaDepositReports
open Catalog

def words : List String := ["הלכה:", "הַשּׁוֹלֵחַ", "יַד", "בַּפִּיקָּדוֹן.", "כֵּינִי", "מַתְנִיתָא.", "כְּשָׁעַת", "תְּבִיעָתוֹ", "בַּבֵּית", "דִּין.", "רַב", "יִרְמְיָה", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְּרִבִּי", "עֲקִיבָה.", "אֲפִילוּ", "בֵית", "הִלֵּל", "חֲלוּקִין", "עָלָיו.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "מַעֲשֶׂה", "הֲוָה", "וְהוֹרָה", "רִבִּי", "כְּרִבִּי", "עֲקִיבָה.", "אָמַר", "רַב", "הוֹשַׁעְיָה.", "בְּשֶׁאֵין", "עֵדִים.", "אֲבָל", "אִם", "יֵשׁ", "עֵדִים", "כָּל", "עַמָּא", "מוֹדְוֵיי", "עַל", "הָדָא", "דְּרִבִּי", "עֲקִיבָה.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "נָסָא", "וְהוֹרֵי", "כְּרִבִּי", "עֲקִיבָה."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 15).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 16).take 1 = ["עֲקִיבָה."]) else
  if p = «rav» then decide ((words.drop 13).take 1 = ["רַב."]) else
  if p = «rav-hoshaya» then decide ((words.drop 34).take 1 = ["הוֹשַׁעְיָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 14).take 3 = ["הֲלָכָה", "כְּרִבִּי", "עֲקִיבָה."] ∧
     (words.drop 28).take 4 = ["וְהוֹרָה", "רִבִּי", "כְּרִבִּי", "עֲקִיבָה."] ∧
     (words.drop 53).take 3 = ["וְהוֹרֵי", "כְּרִבִּי", "עֲקִיבָה."]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 32).take 5 = ["אָמַר", "רַב", "הוֹשַׁעְיָה.", "בְּשֶׁאֵין", "עֵדִים."] ∧
     (words.drop 37).take 4 = ["אֲבָל", "אִם", "יֵשׁ", "עֵדִים"]) ∧
    (hits = [14+1, 28+2, 53+1] ∧ 28 < 35 ∧ 35 < 53) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaDepositReports
