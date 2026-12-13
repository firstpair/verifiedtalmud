import VerifiedTalmud.Catalog
/-! 2:4:9. Taking the passage’s report about David and Rizpah as a counterexample to a Torah prohibition, the remaining ground for a restriction in the model is public appearance. Once a Torah prohibition is excluded, varying the concern for appearances can change the ruling. With a Torah prohibition it could not do so. -/
namespace Talmud.DavidAndRizpahAppearanceArgument
open Catalog

def words : List String := ["רִבִּי", "זְרִיקָן", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "אֵשֶׁת", "חָמִיו", "אֲסוּרָה", "מִפְּנֵי", "מַרְאִית", "הָעַיִן.", "אִי", "תֵימָר", "תּוֹרָה.", "הֲרֵי", "דָוִד", "שֶׁנָּשָׂא", "רִצְפָּה", "בַּת", "אַיָּה.", "שֶׁנֶּאֱמַר", "וַאֶתְּנָה", "לְךָ", "אֶת", "בֵּית", "אֲדוֹנֶיךָ", "וְאֶת", "נְשֵׁי", "אֲדוֹנֶיךָ", "בְּחֵיקֶיךָ.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "שְׁנֵי", "חוֹרְגִים", "שֶׁגָּדְלוּ", "בְבַיִת", "אֶחָד", "אֲסוּרִין", "לְהִינָּשֵׂא", "מִפְּנֵי", "מַרְאִית", "הָעַיִן.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "חֲנִינָה", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ.", "אָמַר.", "יִסְבּוֹן", "בְּאָתָר", "דְּלָא", "חָכְמִין", "לְהוֹן."]

def barred (biblical appearance : Bool) := biblical || appearance
def precedentCompatible (biblical : Bool) := !biblical

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 15).take 1 = ["דָוִד"]) else
  if p = «rizpah-the-daughter-of-aiyah» then decide ((words.drop 17).take 3 = ["רִצְפָּה", "בַּת", "אַיָּה."]) else
  false

theorem textualCase (b a : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     (words.drop 5).take 6 = ["אֵשֶׁת", "חָמִיו", "אֲסוּרָה", "מִפְּנֵי", "מַרְאִית", "הָעַיִן."] ∧
     (words.drop 11).take 9 = ["אִי", "תֵימָר", "תּוֹרָה.", "הֲרֵי", "דָוִד", "שֶׁנָּשָׂא", "רִצְפָּה", "בַּת", "אַיָּה."]) ∧
    ((barred b a = true ∧ precedentCompatible b = true) ↔ b = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     (words.drop 11).take 9 = ["אִי", "תֵימָר", "תּוֹרָה.", "הֲרֵי", "דָוִד", "שֶׁנָּשָׂא", "רִצְפָּה", "בַּת", "אַיָּה."] ∧
     (words.drop 26).take 4 = ["וְאֶת", "נְשֵׁי", "אֲדוֹנֶיךָ", "בְּחֵיקֶיךָ."]) ∧
    (barred b true ≠ barred b false ↔ precedentCompatible b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DavidAndRizpahAppearanceArgument
