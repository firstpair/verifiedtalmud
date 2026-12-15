import VerifiedTalmud.Catalog
/-! 15:8:2. Track only the reciprocal credibility objection raised here. Test Hanina’s proposed facts of presence and detailed description without generalizing them into a universal rule. -/
namespace Talmud.HaninasDetailedReportAboutTheFatherInLaw
open Catalog

def words : List String := ["הלכה:", "קִידֵּשׁ", "אַחַת.", "וּתְהֵא", "נֶאֱמֶנֶת", "לוֹמַר", "מֵת", "חָמִי.", "לֹא", "כֵן", "סָבְרִינָן", "מֵימַר.", "כְּשֵׁם", "שֶׁאֵינָן", "נֶאֱמָנוֹת", "עָלֶיהָ", "כָּךְ", "הִיא", "אֵינָהּ", "נֶאֱמֶנֶת", "עֲלֵיהֶן.", "אָמַר", "רִבִּי", "חֲנִינָא.", "תִּיפְתָּר", "שֶׁהָיָה", "חָמִיהָ", "כָן", "וְסִיְימָהּ."]

abbrev reciprocalBar (conflict _reverseDirection : Bool) := conflict
abbrev qualifies (present described : Bool) := present && described

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 22).take 2 = ["רִבִּי", "חֲנִינָא."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 12).take 9 = ["כְּשֵׁם", "שֶׁאֵינָן", "נֶאֱמָנוֹת", "עָלֶיהָ", "כָּךְ", "הִיא", "אֵינָהּ", "נֶאֱמֶנֶת", "עֲלֵיהֶן."]) ∧
    (reciprocalBar c true = reciprocalBar c false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p d : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 21).take 8 = ["אָמַר", "רִבִּי", "חֲנִינָא.", "תִּיפְתָּר", "שֶׁהָיָה", "חָמִיהָ", "כָן", "וְסִיְימָהּ."]) ∧
    (qualifies p d = true ↔ p = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.HaninasDetailedReportAboutTheFatherInLaw
