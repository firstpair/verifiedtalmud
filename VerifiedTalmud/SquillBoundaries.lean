import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2:1:6–7. One corner is owed for each separate field. A true flag marks flowing water. A brook divides either way, a pool only when it flows. -/
namespace Talmud.SquillBoundaries
open Catalog

def paragraph6 : List String := ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא", "אָמַר", "חֲצוּבוֹת", "מַפְסִיקִין", "לְפֵיאָה.", "רַב", "חִסְדָּא", "בְּעִי", "בָּהֶן", "חִלֵּק", "יְהוֹשֻׁעַ", "אֶת", "הָאָרֶץ.", "אֲתָא", "רִבִּי", "חֲנִינָא", "בְּשֵׁם", "רַב", "חִסְדָּא", "בָּהֶן", "תִּיחֵם", "יְהוֹשֻׁעַ", "אֶת", "הָאָרֶץ."]
def paragraph7 : List String := ["שְׁלוּלִית.", "כָּל", "שֶׁהִיא", "מוֹשֶׁכֶת.", "נַחַל", "אַף", "עַל", "פִּי", "שֶׁאֵינוּ", "מוֹשֶׁךְ."]

def words : List String := paragraph6 ++ paragraph7
abbrev brookDivides (_flows : Bool) := true
abbrev poolDivides (flows : Bool) := flows

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 3 = ["יוֹסֵי", "בֶּן", "חֲנִינָא"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 1 = ["חִסְדָּא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «joshua» then decide ((paragraph6.drop 23).take 2 = ["תִּיחֵם", "יְהוֹשֻׁעַ"]) else
  if p = «rabbi-chanina-b-chama» then decide ((paragraph6.drop 17).take 2 = ["רִבִּי", "חֲנִינָא"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «joshua» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 5).take 3 = ["חֲצוּבוֹת", "מַפְסִיקִין", "לְפֵיאָה."]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (participant «joshua» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 27).take 4 = ["שְׁלוּלִית.", "כָּל", "שֶׁהִיא", "מוֹשֶׁכֶת."] ∧
     (words.drop 31).take 6 = ["נַחַל", "אַף", "עַל", "פִּי", "שֶׁאֵינוּ", "מוֹשֶׁךְ."]) ∧
    (brookDivides f ≠ poolDivides f ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SquillBoundaries
