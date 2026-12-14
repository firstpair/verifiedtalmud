import VerifiedTalmud.Catalog
/-! 2:3:21. A true flag means the hide was torn while the animal lived. The model reads a rounded opening as the sign of that case and a stretched one as the sign of tearing after slaughter. The test is treated as exact for the two cases Rabbi Huna names. Rabbi Yose’s inference about a single organ is not modeled. -/
namespace Talmud.HeartShapeTest
open Catalog

def words : List String := ["כֵּיצַד", "הוּא", "עוֹשֶׂה.", "קוֹרְעָהּ", "עַד", "שֶׁהִיא", "בַחַיִּים", "וּמוֹצִיא", "לִבָּהּ", "לָעֲבוֹדָה", "זָרָה.", "כֵּיצַד", "הוּא", "יוֹדֵעַ.", "רִבִּי", "הוּנָא", "אָמַר.", "בְּשָׁעָה", "שֶׁקּוֹרְעָהּ", "עַד", "שֶׁהִיא", "בַחַיִּים", "הוּא", "נִסְלָל", "וְנֶעֱגָל.", "לְאַחַר", "שְׁחִיטָה", "הוּא", "נִמְשָׁךְ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְתִשְׁמַע", "מִינָּהּ.", "שָׁחַט", "בָּהּ", "סֵימָן", "אֶחָד.", "אַף", "עַל", "גַּב", "דְּתֵימַר.", "אֵין", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "רוּחַ", "חַיִּים", "נֶאֱסָר.", "וָכָא", "נֶאֱסָר."]

abbrev rounded (tornAlive : Bool) := tornAlive

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 14).take 3 = ["רִבִּי", "הוּנָא", "אָמַר."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 29).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 17).take 8 = ["בְּשָׁעָה", "שֶׁקּוֹרְעָהּ", "עַד", "שֶׁהִיא", "בַחַיִּים", "הוּא", "נִסְלָל", "וְנֶעֱגָל."]) ∧
    (rounded a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 25).take 4 = ["לְאַחַר", "שְׁחִיטָה", "הוּא", "נִמְשָׁךְ."]) ∧
    (rounded a ≠ rounded b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HeartShapeTest
