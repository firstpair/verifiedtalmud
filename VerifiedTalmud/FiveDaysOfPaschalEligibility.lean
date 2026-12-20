import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:5:1. Use the numbered ritual days in the text, and the seventh and eighth days in the additional pair from which Yose draws his inference. The same interval does not identify the two sets of cases. Use one and two days of observation for the first two categories and the third as entry to the final category. Restrict the comparison to consecutive entries of this table. -/
namespace Talmud.FiveDaysOfPaschalEligibility
open Catalog

def words : List String := ["משנה:", "זָב", "שֶׁרָאָה", "שְׁתֵּי", "רְאִיּוֹת", "שׁוֹחֲטִין", "עָלָיו", "בַּשְּׁבִיעִי.", "רָאָה", "שָׁלֹשׁ", "שׁוֹחֲטִין", "עָלָיו", "בַּשְּׁמִינִי.", "וְכֵן", "שׁוֹמֶרֶת", "יוֹם", "כְּנֶגֶד", "יוֹם", "שׁוֹחֲטִין", "עָלֶיהָ", "בַּשֵּׁנִי.", "רָאָת", "שְׁנֵי", "יָמִים", "שׁוֹחֲטִין", "עָלֶיהָ", "בַשְּׁלִישִׁי.", "וְהַזָּבָה", "שׁוֹחֲטִין", "עָלֶיהָ", "בַּשְּׁמִינִי:"]
def context8s5p2 : List String := ["הלכה:", "תַּנֵּי", "רִבִּי", "חִיָיה.", "נִדְּה", "שׁוֹחֲטִין", "עָלֶיהָ", "בַשְּׁמִינִי.", "בּוֹעֵל", "נִדָּה", "שׁוֹחֲטִין", "עָלָיו", "בַּשְּׁבִיעִי.", "אָמַר", "רִבִּי", "יוֹסֵה.", "הָדָא", "אָמְרָה", "שֶׁבּוֹעֵל", "נִדָּה", "טָהוֹר", "בַּיּוֹם", "הַשְּׁבִיעִי", "שֶׁלּוֹ."]


def man (third : Bool) : Nat := if third then 8 else 7
def woman (days : Nat) := if days = 1 then 2 else if days = 2 then 3 else 8

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((context8s5p2.drop 1).take 3 = ["תַּנֵּי", "רִבִּי", "חִיָיה."]) else
  if p = «yose-paschal-day» then decide ((context8s5p2.drop 13).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  false

theorem increaseByOne :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «yose-paschal-day» = true ∧
     (context8s5p2.drop 4).take 9 = ["נִדְּה", "שׁוֹחֲטִין", "עָלֶיהָ", "בַשְּׁמִינִי.", "בּוֹעֵל", "נִדָּה", "שׁוֹחֲטִין", "עָלָיו", "בַּשְּׁבִיעִי."] ∧
     (words.drop 1).take 12 = ["זָב", "שֶׁרָאָה", "שְׁתֵּי", "רְאִיּוֹת", "שׁוֹחֲטִין", "עָלָיו", "בַּשְּׁבִיעִי.", "רָאָה", "שָׁלֹשׁ", "שׁוֹחֲטִין", "עָלָיו", "בַּשְּׁמִינִי."]) ∧
    (man true = man false + 1 ∧ (man false, man true) = (7, 8)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem differentSteps (d : Nat) :
    ((words.drop 13).take 8 = ["וְכֵן", "שׁוֹמֶרֶת", "יוֹם", "כְּנֶגֶד", "יוֹם", "שׁוֹחֲטִין", "עָלֶיהָ", "בַּשֵּׁנִי."] ∧
     (words.drop 21).take 6 = ["רָאָת", "שְׁנֵי", "יָמִים", "שׁוֹחֲטִין", "עָלֶיהָ", "בַשְּׁלִישִׁי."] ∧
     (words.drop 27).take 4 = ["וְהַזָּבָה", "שׁוֹחֲטִין", "עָלֶיהָ", "בַּשְּׁמִינִי:"]) ∧
    (1 ≤ d → d ≤ 2 → (woman (d+1) - woman d = 5 ↔ d = 2) ∧ woman d < woman (d+1)) := by
  refine ⟨by decide, ?_⟩
  unfold woman
  grind

end Talmud.FiveDaysOfPaschalEligibility
