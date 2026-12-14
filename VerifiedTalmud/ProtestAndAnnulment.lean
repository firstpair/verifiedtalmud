import VerifiedTalmud.Catalog
/-! 4:4:2–4. The case is a wife given control of her husband’s property. The flag records his protest. The same person who annulled the vow annuls the obligation upon her. Compare two candidates. -/
namespace Talmud.ProtestAndAnnulment
open Catalog

def paragraph2 : List String := ["הלכה:", "הָאִשָּׁה", "שֶׁנָּדְרָה", "בַנָּזִיר", "כול׳.", "הָא", "לִיקַּדֵּשׁ", "קָדְשָׁה.", "אֶלָּא", "בְּשֶׁנָּתַן", "לָהּ", "אַחֵר", "מַתָּנָה", "וְאָמַר", "לָהּ.", "עַל", "מְנָת", "שֶׁלֹּא", "יְהֵא", "לְבַעֲלֵיךְ", "רְשׁוּת", "בָּהֶן.", "שֶׁלָּהּ", "הֵן.", "אָמַר", "רִבִּי", "מַתַּנְיָיה.", "בַּמְשַׁלֶּטֶת", "עַל", "נְכָסָיו.", "וְאִם", "בָּא", "וּמִיחָה", "לֹא", "קָדְשָׁה.", "וְאִם", "לָאו", "קָדְשָׁה."]
def paragraph3 : List String := ["תַּמָּן", "אַתְּ", "מוֹצֵא", "אוֹמֵר.", "תִּרְעֶה", "בָעֵדֶר.", "וָכָא", "אַתְּ", "אָמַר", "אָכֵן.", "תַּמָּן", "הַזָּקֵן", "עוֹקֵר", "אֶת", "הַנֶּדֶר", "מֵעִיקָּרוֹ.", "בְּרַם", "הָכָא", "אֵינוֹ", "עוֹקֵר", "אֶלָּא", "מִיכָּן", "וְלָבֹא."]
def paragraph4 : List String := ["מִי", "מֵיפֵר", "אֶת", "שֶׁעָלֶיהָ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "גְּזֵירַת", "הַכָּתוּב", "הִיא.", "הֵפֵר", "אֶת", "נִדְרָהּ.", "הֵפֵר", "אֶת", "מַה", "שֶׁעָלֶיהָ.", "מִי", "שֶׁהוּא", "הֵיפֵר", "נִדְרָהּ", "הוּא", "מֵיפֵר", "מַה", "שֶׁעָלֶיהָ."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev consecrated (protested : Bool) := !protested
abbrev annulsOffering (annulledVow : Bool) := annulledVow

def inPassage (p : Person) : Bool :=
  if p = «rebbi-mattaniah» then decide ((words.drop 25).take 2 = ["רִבִּי", "מַתַּנְיָיה."]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 67).take 3 = ["יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rebbi-mattaniah» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 30).take 8 = ["וְאִם", "בָּא", "וּמִיחָה", "לֹא", "קָדְשָׁה.", "וְאִם", "לָאו", "קָדְשָׁה."]) ∧
    (consecrated p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-mattaniah» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 80).take 8 = ["מִי", "שֶׁהוּא", "הֵיפֵר", "נִדְרָהּ", "הוּא", "מֵיפֵר", "מַה", "שֶׁעָלֶיהָ."]) ∧
    (annulsOffering a = annulsOffering b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ProtestAndAnnulment
