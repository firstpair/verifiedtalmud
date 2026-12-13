import VerifiedTalmud.Catalog
/-! 9:5:7. Compare requiring a hard wadi, accepting any wadi, and accepting even its absence. Dropping hardness alone changes the result exactly at an existing soft site. The final relaxation is associated with Rabbi Shimon ben Yoḥai. The site that distinguishes the first two rules can never distinguish the last two. Rabbi Yoḥanan cautions against relying on the isolated teaching. -/
namespace Talmud.ShimonAndTheAbsentWadi
open Catalog

def words : List String := ["אֵיתָן", "כִּשְׁמוּעוֹ", "קָשֶׁה.", "אֵיתָן", "מוֹשָׁבֶיךְ", "וְשִׂים", "בַּסֶּלַע", "קִינֶּךָ.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "אֵיתָן", "כָּשֵׁר.", "וְדִכְוָותָהּ.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "הַנַּחַל", "כָּשֵׁר.", "תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "הוֹרִידוּ", "וְהוֹרִידוּ.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "נַחַל.", "דְּהָדָא", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "מִן", "אִילֵּין", "דְּהָכָא", "הָכִן.", "דְּאָמַר", "רִבִּי", "יוֹחָנָן.", "כָּל", "אִילֵּין", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "מִן", "אִילֵּין", "דְּהָכִן", "אָכִן", "יְחִידִין", "אִינּוּן", "וְלֹא", "סָמְכִין", "עֲלֵיהוֹן."]

def evaluations (wadi hard : Bool) := (wadi && hard, wadi, true)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 43).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (w h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["אַף", "עַל", "פִּי", "שֶׁאֵין", "אֵיתָן", "כָּשֵׁר."] ∧
     (words.drop 28).take 5 = ["אַף", "עַל", "פִּי", "שֶׁאֵין", "נַחַל."]) ∧
    ((evaluations w h).1 ≠ (evaluations w h).2.1 ↔ w = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

theorem consequence (w h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 55).take 5 = ["יְחִידִין", "אִינּוּן", "וְלֹא", "סָמְכִין", "עֲלֵיהוֹן."]) ∧
    ((evaluations w h).1 ≠ (evaluations w h).2.1 → (evaluations w h).2.1 = (evaluations w h).2.2) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

end Talmud.ShimonAndTheAbsentWadi
