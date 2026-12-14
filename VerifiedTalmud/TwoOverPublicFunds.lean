import VerifiedTalmud.Catalog
/-! 5:2:4–5. Let n be the number appointed over communal money. Count the tablets one by one. The teaching about Moses’ wealth from the chips is not quantified. -/
namespace Talmud.TwoOverPublicFunds
open Catalog

def paragraph4 : List String := ["אֵין", "עוֹשִׂין", "שְׂרָרָה", "עַל", "הַצִּיבּוּר", "בְּמָמוֹן", "פָּחוּת", "מִשְּׁנַיִם.", "רִבִּי", "נַחְמָן", "בְשֵׁם", "רִבִּי", "מָנָא.", "עַל", "שֵׁם", "וְהֵם", "יִקְחוּ", "אֶת", "הַזָּהָב", "וְאֶת", "הַתְּכֵלֶת", "וְאֶת", "הָאַרְגָּמָן."]
def paragraph5 : List String := ["אָמַר", "רִבִּי", "חָמָא", "בֵּירִבִּי", "חֲנִינָה.", "מִפְּסוֹלֶת", "הַלּוּחוֹת", "הֶעֱשִׁיר", "מֹשֶׁה.", "הָדָא", "הוּא", "דִכְתִיב", "פְּסָל", "לְךָ", "שְׁנֵי", "לוּחוֹת", "אֲבָנִים.", "פְּסָל", "לְךָ", "שֶׁתְּהֵא", "הַפְּסוֹלֶת", "שֶׁלָּךָ.", "אָמַר", "רִבִּי", "חָנִין.", "מַחְצֵב", "שֶׁלְאֲבָנִים", "טוֹבוֹת", "וּמַרְגָּלִיוֹת", "בָּרָא", "לוֹ", "הַקָּדוֹשּׁ", "בָּרוּךְ", "הוּא", "מִתּוֹךְ", "אֳהָלוֹ", "וּמִמֶּנּוּ", "הֶעֱשִׁיר", "מֹשֶׁה."]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 25).take 2 = ["חָמָא", "בֵּירִבִּי"]) else
  if p = «moses» then decide ((words.drop 31).take 1 = ["מֹשֶׁה."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «moses» = true ∧
     (words.drop 0).take 8 = ["אֵין", "עוֹשִׂין", "שְׂרָרָה", "עַל", "הַצִּיבּוּר", "בְּמָמוֹן", "פָּחוּת", "מִשְּׁנַיִם."]) ∧
    (¬ (2 ≤ n) ↔ n = 0 ∨ n = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «moses» = true ∧
     (words.drop 35).take 5 = ["פְּסָל", "לְךָ", "שְׁנֵי", "לוּחוֹת", "אֲבָנִים."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoOverPublicFunds
