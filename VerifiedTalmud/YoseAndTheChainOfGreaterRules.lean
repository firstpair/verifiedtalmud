import VerifiedTalmud.Catalog
/-! 7:1:2. Model the successive comparisons as cumulative filters for land work, human food and storage. The resulting membership profile is always an initial block, even if an excluded case meets a later condition. In this simplified sequence, only produce passing both earlier restrictions but failing the storage criterion separates the last two categories. -/
namespace Talmud.YoseAndTheChainOfGreaterRules
open Catalog

def words : List String := ["הלכה:", "כְּלָל", "גָּדוֹל", "אָמְרוּ", "בַשַּׁבָּת", "כול׳.", "מָהוּ", "גָדוֹל.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "שֶׁהוּא", "גָדוֹל", "מִכְּלָל", "שְׁבִיעִית.", "שֶׁהַשַּׁבָּת", "חָלָה", "עַל", "הָכֹּל", "וּשְׁבִיעִית", "אֵינָהּ", "חָלָה", "אֶלָּא", "עַל", "עֲבוֹדַת", "הָאָרֶץ", "בִּלְבַד.", "תַּמָּן", "תַּנִּינָן.", "כְּלָל", "גָּדוֹל", "אָמְרוּ", "בַּשְּׁבִיעִית.", "מָהוּ", "כְּלָל", "גָדוֹל.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "שֶׁהוּא", "גָדוֹל", "מִכְּלָל", "מַעְשְׂרוֹת.", "שֶׁהַשְּׁבִיעִית", "חָלָה", "בֵין", "עַל", "אוֹכְלֵי", "אָדָם", "בֵּין", "עַל", "אוֹכְלֵי", "בְהֵמָה.", "וּמַעְשְׂרוֹת", "אֵינָן", "חָלִין", "אֶלָּא", "עַל", "אוֹכְלֵי", "אָדָם", "בִּלְבַד.", "תַּנֵּי", "בַּר", "קַפָּרָא.", "כְּלָל", "גָּדוֹל", "אָמְרוּ", "בְמַעְשְׂרוֹת.", "מָהוּ", "כְּלָל", "גָדוֹל.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "שֶׁהוּא", "גָדוֹל", "מִכְּלָל", "פֵּיאָה.", "שֶׁהַמַּעְשְׂרוֹת", "חָלִין", "בֵּין", "עַל", "דָּבָר", "שֶׁמַּכְנִסוֹ", "לְקִיּוּם", "וּבֵין", "עַל", "דָּבָר", "שֶׁאֵין", "מַכְנִיסוֹ", "לְקִיּוּם.", "וּפֵיאָה", "אֵינָהּ", "חָלָה", "אֶלָּא", "עַל", "דָּבָר", "שֶׁמַּכְנִיסוֹ", "לְקִיּוּם.", "וְאִית", "דְבָעֵי", "מֵימַר.", "מָהוּ", "גָדוֹל.", "מִיכָּן", "שֶׁיֵּשׁ", "לְמַטָּה", "מִמֶּנּוּ."]

def scope (land food stored : Bool) := [true,land,land && food,land && food && stored]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 10).take 3 = ["יוֹסֵה", "בֵּירִבִּי", "בּוּן."]) else
  if p = «bar-kappara» then decide ((words.drop 66).take 2 = ["בַּר", "קַפָּרָא."]) else
  false

theorem textualCase (l f s : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 17).take 4 = ["שֶׁהַשַּׁבָּת", "חָלָה", "עַל", "הָכֹּל"] ∧
     (words.drop 26).take 3 = ["עֲבוֹדַת", "הָאָרֶץ", "בִּלְבַד."] ∧
     (words.drop 62).take 3 = ["אוֹכְלֵי", "אָדָם", "בִּלְבַד."] ∧
     (words.drop 100).take 5 = ["אֶלָּא", "עַל", "דָּבָר", "שֶׁמַּכְנִיסוֹ", "לְקִיּוּם."]) ∧
    (scope l f s = List.replicate ((scope l f s).filter id).length true ++ List.replicate (4 - ((scope l f s).filter id).length) false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> cases s <;> decide

theorem consequence (l f s : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 15).take 2 = ["מִכְּלָל", "שְׁבִיעִית."] ∧
     (words.drop 45).take 2 = ["מִכְּלָל", "מַעְשְׂרוֹת."] ∧
     (words.drop 93).take 4 = ["דָּבָר", "שֶׁאֵין", "מַכְנִיסוֹ", "לְקִיּוּם."] ∧
     (words.drop 110).take 4 = ["מִיכָּן", "שֶׁיֵּשׁ", "לְמַטָּה", "מִמֶּנּוּ."]) ∧
    (scope l f s = [true,true,true,false] ↔ l = true ∧ f = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> cases s <;> decide

end Talmud.YoseAndTheChainOfGreaterRules
