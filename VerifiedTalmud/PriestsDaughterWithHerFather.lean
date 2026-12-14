import VerifiedTalmud.Catalog
/-! 7:1:4. Death 1 is burning and death 2 stoning. A true flag marks the daughter herself, as against her partner or false witnesses. -/
namespace Talmud.PriestsDaughterWithHerFather
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה.", "כָּל", "מִיתָה", "שֶׁהִיא", "לְמַטָּה", "מִמִּיתַת", "אָבִיהָ", "בִשְׂרֵיפָה.", "כְּשֶׁהִיא", "אֶצֶל", "אָבִיהָ", "עִם", "אָבִיהָ", "בִשְׂרֵיפָה", "וְעִם", "חָמִיהָ", "בִסְקִילָה.", "אֶת", "אָבִיהָ", "הִיא", "מְחַלֶּלֶת", "בָּאֵשׁ", "תִּשָּׂרֵף.", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר.", "עִם", "אָבִיהָ", "בִשְׂרֵיפָה", "עִם", "חָמִיהָ", "בִסְקִילָה.", "הִיא", "בִשְׂרֵיפָה", "וְאֵין", "בּוֹעֲלָהּ", "בִּשְׂרֵיפָה.", "הִיא", "בִשְׂרֵיפָה", "וְאֵין", "זוֹמְמֶיהָ", "בִּשְׂרֵיפָה.", "כְּיוֹצֵא", "בָהֶם", "בִּשְׂרֵיפָה", "הִיא", "וָהֵן", "בִּשְׂרֵיפָה.", "כְּיוֹצֵא", "בָהֶן", "בִּסְקִילָה", "הִיא", "וָהֵן", "בִּסְקִילָה.", "כְּיוֹצֵא", "בָהֶן", "בְּחֶנֶק", "הֵן", "בִּשְׂרֵיפָה", "וְהוּא", "בְּחֶנֶק."]

def penalty (withFather : Bool) : Nat := if withFather then 1 else 2
abbrev burned (isTheDaughter : Bool) := isTheDaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 3).take 3 = ["רִבִּי", "יוֹסֵי", "בֶן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 29).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 5 = ["עִם", "אָבִיהָ", "בִשְׂרֵיפָה", "עִם", "חָמִיהָ"]) ∧
    (penalty true = 1 ∧ penalty false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 4 = ["הִיא", "בִשְׂרֵיפָה", "וְאֵין", "בּוֹעֲלָהּ"]) ∧
    (burned d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PriestsDaughterWithHerFather
