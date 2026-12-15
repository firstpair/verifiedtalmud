import VerifiedTalmud.Catalog
/-! 6:8:2–3. The first flag says the animal’s rules were fixed from the start, the second that he is at home. Because the animal at the start carries unspecified rules, he need not specify even at home. The first flag says it is dipped into the sauce, the second that the verse “he puts it on the fire” applies. The sacrifice too must be in the fire, so both are needed. -/
namespace Talmud.NaziriteShoulderDippedInSauce
open Catalog

def paragraph2 : List String := ["הלכה:", "הֲווֹן", "בָּעֵיי", "מֵימַר.", "בְּשֶׁלֹּא", "פֵּירֵשׁ.", "הָא", "בְּתוֹךְ", "בֵּיתוֹ", "פֵּירֵשׁ.", "אָמְרִין.", "אֲפִילוּ", "בְּתוֹךְ", "בֵּיתוֹ", "פֵּירֵשׁ", "לֹא.", "לָמָּה.", "בְּהֵמָה", "עָלֶיהָ", "הֲלָכוֹת", "סְתוּמוֹת", "כַּתְּחִילָּה."]
def paragraph3 : List String := ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רַב.", "טוֹבְלוֹ", "בָּרוֹטֶב.", "מַה", "טַעֲמָא.", "וְנָתַן", "עַל", "הָאֵשׁ.", "אַף", "הַזֶּבַח", "יְהֵא", "בָאֵשׁ."]

def words : List String := paragraph2 ++ paragraph3
abbrev mustSpecify (rulesFixedAtStart atHome : Bool) : Bool := rulesFixedAtStart && atHome
abbrev cookedRightly (inSauce fireVerse : Bool) : Bool := inSauce && fireVerse

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 22).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם"]) else
  if p = «rav» then decide ((words.drop 26).take 2 = ["בְּשֵׁם", "רַב."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 5 = ["אֲפִילוּ", "בְּתוֹךְ", "בֵּיתוֹ", "פֵּירֵשׁ", "לֹא."]) ∧
    (mustSpecify false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 2 = ["טוֹבְלוֹ", "בָּרוֹטֶב."]) ∧
    (cookedRightly true true = true ∧ cookedRightly false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NaziriteShoulderDippedInSauce
