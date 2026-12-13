import VerifiedTalmud.Catalog
/-! 9:1:16. Read the two final conditionals as constraints on the two legal descriptions in the reply. Their conjunction rules out joint membership. This is a formal reading of the answer, without a claim about other cases. Enumerate all pairs satisfying both exclusions. There are three, including a case where neither description holds. -/
namespace Talmud.HaggaiAndTheTwoExclusiveDescriptions
open Catalog

def words : List String := ["רִבִּי", "חַגַּיי", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "מַהוּ", "שֶׁיְּהֵא", "הַוְולָד", "מַמְזֵר", "כְּרִבִּי", "יוּדָה.", "אָמַר", "לֵיהּ.", "לֹא", "יָבוֹא", "פְצוּעַ", "דַּכָּא", "וּכְרוּת", "שָׁפְכָה", "בִּקְהַל", "יְי", "הִפְסִיק", "הָעִנְיָין.", "וְיַפְסִיק", "הָעְנְיָין", "לְעִנְיָין", "אֵשֶׁת", "אָב.", "אֵשֶׁת", "אָב", "בִּכְלָל", "כָּל", "הָעֲרָיוֹת", "הָיְתָה", "וְיָצָאת", "מִכְּלָלָהּ", "לְלַמֵּד", "עַל", "כָּל", "הָעֲרָיוֹת", "לְמַמְזֵר.", "וְתֵצֵא", "אֲנוּסָה", "וּתְלַמֵּד", "עַל", "כָּל", "הָאֲונֻסִים", "לְאִסּוּר.", "אֵשֶׁת", "אָב", "בִּכְלָל", "כָּל", "הָעֲרָיוֹת", "הָיָית", "וְיָצָאת", "מִכְּלָלָהּ", "לְלַמֵּד", "עַל", "כָּל", "הָעֲרָיוֹת", "לְמַמְזֵר.", "אִית", "לָךְ", "מֵימַר", "הָכָא.", "אֲנוּסָה", "בִּכְלָל", "הָיָית", "וְיָצָאת", "מִכְּלָלָהּ", "לְלַמֵּד", "עַל", "כָּל", "הָאֲונֻסִים.", "וְתֵצֵא", "אֵשֶׁת", "אָב", "וּתְלַמֵּד", "עַל", "אֲנוּסָתָהּ.", "אָמַר", "לֵיהּ.", "אִם", "אֵשֶׁת", "אָב", "הִיא", "אֵינָהּ", "אֲנוּסָה.", "וְאִם", "אֲנוּסָה", "הִיא", "אֵינָהּ", "אֵשֶׁת", "אָב."]

def separates (a b : Bool) := (!a || !b) && (!b || !a)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 0).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["כְּרִבִּי", "יוּדָה."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 83).take 6 = ["אִם", "אֵשֶׁת", "אָב", "הִיא", "אֵינָהּ", "אֲנוּסָה."] ∧
     (words.drop 89).take 6 = ["וְאִם", "אֲנוּסָה", "הִיא", "אֵינָהּ", "אֵשֶׁת", "אָב."]) ∧
    (separates a b = true ↔ ¬ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 2 = ["הִפְסִיק", "הָעִנְיָין."] ∧
     (words.drop 62).take 4 = ["אִית", "לָךְ", "מֵימַר", "הָכָא."] ∧
     (words.drop 89).take 6 = ["וְאִם", "אֲנוּסָה", "הִיא", "אֵינָהּ", "אֵשֶׁת", "אָב."]) ∧
    (let options := [(true,true),(true,false),(false,true),(false,false)]; (options.filter fun p => separates p.1 p.2) = [(true,false),(false,true),(false,false)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaggaiAndTheTwoExclusiveDescriptions
