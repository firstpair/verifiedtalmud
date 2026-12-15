import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4:4:2–4. Test the scope of the teaching and the limit on duration together. Leave a reversed vow outside this test. The extra bather adds heat to the pool and takes heat away in the bathhouse. Test only the warming benefit. -/
namespace Talmud.YaqimAndTheDirectionOfBenefit
open Catalog

def paragraph2 : List String := ["הלכה:", "הַמּוּדָּר", "הֲנָיָיה", "מֵחֲבִירוֹ", "כול׳.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים", "אָמַר.", "שֶׁלֹּא", "יִשְׁהֶא."]
def paragraph3 : List String := ["מַתְנִיתָא", "בְּשֶׁאָסַר", "הָרוֹפֵא", "נְכָסָיו", "עָלָיו.", "אֲבָל", "אִם", "אָסַר", "הָחוֹלֶה", "נְכָסָיו", "עָלָיו", "שֶׁלָּרוֹפֵא", "הוּא", "חָטָא", "עַל", "נַפְשֵׁיהּ."]
def paragraph4 : List String := ["אֲבָל", "לֹא", "בְאַמְבָּטִי", "קְטַנָּה.", "דְּהוּא", "מְרַתֵּחַ", "לֵיהּ.", "תַּנֵּי", "רוֹחֵץ", "עִמּוֹ", "בְּמֶרְחַץ", "קְטַנָּה.", "דִּי", "נְסַב", "אֶישַתָֿא."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev withinVisit (healerForbids lingers : Bool) := healerForbids && !lingers
abbrev heatBenefit (small addsHeat : Bool) := small && addsHeat

def inPassage (p : Person) : Bool :=
  if p = «rebbi-simeon-b-yaqim» then decide ((words.drop 5).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים"]) else
  false

theorem textualCase (h l : Bool) :
    (inPassage «rebbi-simeon-b-yaqim» = true ∧
     (words.drop 5).take 7 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים", "אָמַר.", "שֶׁלֹּא", "יִשְׁהֶא."] ∧
     (words.drop 12).take 5 = ["מַתְנִיתָא", "בְּשֶׁאָסַר", "הָרוֹפֵא", "נְכָסָיו", "עָלָיו."]) ∧
    (withinVisit h l = true ↔ h = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence  :
    (inPassage «rebbi-simeon-b-yaqim» = true ∧
     (words.drop 28).take 7 = ["אֲבָל", "לֹא", "בְאַמְבָּטִי", "קְטַנָּה.", "דְּהוּא", "מְרַתֵּחַ", "לֵיהּ."] ∧
     (words.drop 35).take 8 = ["תַּנֵּי", "רוֹחֵץ", "עִמּוֹ", "בְּמֶרְחַץ", "קְטַנָּה.", "דִּי", "נְסַב", "אֶישַתָֿא."]) ∧
    (heatBenefit true true = true ∧ heatBenefit true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YaqimAndTheDirectionOfBenefit
