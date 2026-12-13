import VerifiedTalmud.Catalog
/-! 8:1:5. The passage contrasts Rabbi Yoḥanan with narrower views on the priest, the sacred goods and the period. Combining the narrower tests for comparison, the expanded reading adds exactly those cases with a positive count of failed conditions. Among initially excluded cases, allowing a change to just one of the three inputs can achieve acceptance precisely when there is exactly one failed test. -/
namespace Talmud.YohananAndTheScopeOfPriestlyStatus
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרַב", "בִּלְבַד", "כֹּהֵן", "מַקְרִיב.", "וְעַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "וַאֲפִילוּ", "כָל", "כֹּהֵן.", "עַל", "דַּעְתֵּיהּ", "דְּרַב", "וּבִלְבַד", "בְּקָדְשֵׁי", "מִקְדָּשׁ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "וַאֲפִילוּ", "בְּקָדְשֵׁי", "הַגְּבוּל.", "עַל", "דַּעְתַּיְיהוּ", "דְּרַבָּנִין", "וּבִלְבַד", "בִשְׁעַת", "מִקְדָּשׁ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "וַאֲפִילוּ", "בִּזְמַן", "הַזֶּה."]

def narrow (serves temple thenEra : Bool) := serves && temple && thenEra
def failures (a b c : Bool) := (!a).toNat + (!b).toNat + (!c).toNat

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דְּרַב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["דְּרִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 3 = ["בִּלְבַד", "כֹּהֵן", "מַקְרִיב."] ∧
     (words.drop 10).take 3 = ["וַאֲפִילוּ", "כָל", "כֹּהֵן."] ∧
     (words.drop 17).take 2 = ["בְּקָדְשֵׁי", "מִקְדָּשׁ."] ∧
     (words.drop 23).take 3 = ["וַאֲפִילוּ", "בְּקָדְשֵׁי", "הַגְּבוּל."] ∧
     (words.drop 36).take 3 = ["וַאֲפִילוּ", "בִּזְמַן", "הַזֶּה."]) ∧
    (narrow a b c = false ↔ 0 < failures a b c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 6 = ["עַל", "דַּעְתַּיְיהוּ", "דְּרַבָּנִין", "וּבִלְבַד", "בִשְׁעַת", "מִקְדָּשׁ."] ∧
     (words.drop 32).take 7 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "וַאֲפִילוּ", "בִּזְמַן", "הַזֶּה."]) ∧
    ((narrow a b c = false ∧ (narrow true b c = true ∨ narrow a true c = true ∨ narrow a b true = true)) ↔ failures a b c = 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.YohananAndTheScopeOfPriestlyStatus
