import VerifiedTalmud.Catalog
/-! 3:3:1. Assume a lawfully acquired branch of permitted origin. Treat wilting as short of drying out. Hold the other defects fixed while varying the leaves. Use the Mishnah’s positive rain-fed example to test the reading that extends the sites. Abba Shaul applies the plural to two uses. That separate reading need not supply an exclusion of rain-fed land. -/
namespace Talmud.AWillowFromRainFedGround
open Catalog

def words : List String := ["משנה:", "עֲרָבָה", "גְזוּלָה", "וִיבֵישָׁה", "פְּסוּלָה.", "שֶׁל", "אֲשֵׁירָה", "וְשֶׁל", "עִיר", "הַנִּדַּחַת", "פְּסוּלָה.", "נִקְטַם", "רֹאשָׁהּ", "נִפְרְצוּ", "עָלֶיהָ", "וְהַצַּפְצָפָה", "פְּסוּלָה.", "כְּמוּשָׁה", "וְשֶׁנָּשְׁרוּ", "מִקְצַת", "עָלֶיהָ", "וְשֶׁל", "בַּעַל", "כְּשֵׁירָה:"]
def context3s3p2 : List String := ["הלכה:", "כְּתִיב.", "וְעַרְבֵי", "נָחַל.", "אֵין", "לִי", "אֶלָּא", "שֶׁל", "נַחַל.", "שֶׁלְבַּעַל", "וְשֶׁלְהָרִים", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "וְעַרְבֵי.", "אַבָּא", "שָׁאוּל", "אוֹמֵר.", "עַרְבֵי", "נָחַל", "שְׁתַּיִם.", "עֲרָבָה", "לְלוּלָב", "וַעֲרָבָה", "לַמִּקְדָּשׁ.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "וְעַרְבֵי", "נָחַל.", "פְּרָט", "לְצַפְצֶפֶת.", "אֵי", "זֶהוּ", "שֶׁלְצַפְצֶפֶת.", "הָעֲשׂוּיָה", "כְמִין", "מַגָּל.", "תַּנֵּי.", "כְּמִין", "מַגָּל", "פְּסוּלָה.", "כְּמִין", "מֶסֶר", "(פְּסוּלָה)", "[כְּשֵׁירָה].", "אֵי", "זוֹ", "הִיא", "עֲרָבָה", "פְסוּלָה.", "עָלֶה", "עָגוֹל", "וְקָנֶה", "לָבָן.", "אֵי", "זוֹ", "הִיא", "עֲרָבָה", "כְשֵׁירָה.", "עָלֶה", "אָרוֹךְ", "וְקָנֶה", "אָדוֹם."]


inductive Leaves where
  | intact | partlyFallen | broken
  deriving DecidableEq
def fit (dry tip tzaftzafa : Bool) (leaves : Leaves) :=
  !dry && !tip && !tzaftzafa && decide (leaves ≠ .broken)
def grounds (brook : Bool) (extended : Bool) := brook || extended

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((context3s3p2.drop 15).take 3 = ["אַבָּא", "שָׁאוּל", "אוֹמֵר."]) else
  false

theorem partialLoss (d t s : Bool) :
    ((words.drop 1).take 4 = ["עֲרָבָה", "גְזוּלָה", "וִיבֵישָׁה", "פְּסוּלָה."] ∧
     (words.drop 11).take 6 = ["נִקְטַם", "רֹאשָׁהּ", "נִפְרְצוּ", "עָלֶיהָ", "וְהַצַּפְצָפָה", "פְּסוּלָה."] ∧
     (words.drop 17).take 7 = ["כְּמוּשָׁה", "וְשֶׁנָּשְׁרוּ", "מִקְצַת", "עָלֶיהָ", "וְשֶׁל", "בַּעַל", "כְּשֵׁירָה:"]) ∧
    (fit d t s .partlyFallen ≠ fit d t s .broken ↔ d = false ∧ t = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> cases s <;> decide

theorem twoReadingsOfPlural (b : Bool) :
    (inPassage «abba-shaul» = true ∧
     (context3s3p2.drop 9).take 3 = ["שֶׁלְבַּעַל", "וְשֶׁלְהָרִים", "מְנַיִין."] ∧
     (context3s3p2.drop 21).take 4 = ["עֲרָבָה", "לְלוּלָב", "וַעֲרָבָה", "לַמִּקְדָּשׁ."] ∧
     (words.drop 21).take 3 = ["וְשֶׁל", "בַּעַל", "כְּשֵׁירָה:"]) ∧
    (grounds b true ≠ grounds b false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AWillowFromRainFedGround
