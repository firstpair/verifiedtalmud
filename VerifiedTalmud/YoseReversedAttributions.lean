import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:1:8. Count the two introductions and identify the ordinal immediately after each. The two cases concern separate entry and remaining in the sanctuary. The command to enter precedes his first correction. The command to leave follows the second group answer and precedes his last correction. -/
namespace Talmud.YoseReversedAttributions
open Catalog

def words : List String := ["הַכֹּל", "מוֹדִין", "שֶׁאִם", "הִכְנִיסָן", "אַחַת", "אַחַת", "כִּיפֵּר.", "אֶלָּא", "שֶׁהוּא", "עוֹבֵר", "מִשֵּׁם", "הַכְנָסָה", "[יְתֵירָה].", "עַל", "אֵיזֶה", "מֵהֶן", "הוּא", "עוֹבֵר.", "חֲבֵרַיָיא", "אָמְרֵי.", "עַל", "הָאַחֲרוֹנָה.", "אָמַר", "לֹו", "רִבִּי", "יוֹסֵי.", "אוֹמֵר", "לֹו.", "הִיכָּנֵס.", "וְאַתּ", "אָמַר", "הָכֵין.", "אֶלָּא", "עַל", "הָרִאשׁוֹנְה.", "תַּמָּן", "תַּנִּינָן.", "הִשְׁתַּחֲוָה", "אוֹ", "שֶׁשָּׁהָא", "כְּדֵי", "הִשְׁתַּחֲוָיָה.", "עַל", "אֵי", "זוֹ", "מֵהֶן", "הוּא", "עוֹבֵר.", "חֲבֵרַיָיא", "אָמְרֵי.", "עַל", "הָרִאשׁוֹנְה.", "אָמַר", "לֹו", "רִבִּי", "יוֹסֵי.", "אוֹמֵר", "לֹו.", "צֵא.", "וְאַתּ", "אָמַר", "הָכֵין.", "אֶלָּא", "עַל", "הָאַחֲרוֹנָה."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 18).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula



def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 24).take 5 = ["רִבִּי", "יוֹסֵי.", "אוֹמֵר", "לֹו.", "הִיכָּנֵס."]) else
  false

theorem textualCase  :
    (participant «rabbi-yose-b-zevida» = true) ∧
    (((words.drop 18).take 4 = ["חֲבֵרַיָיא", "אָמְרֵי.", "עַל", "הָאַחֲרוֹנָה."] ∧
     (words.drop 32).take 3 = ["אֶלָּא", "עַל", "הָרִאשׁוֹנְה."] ∧
     (words.drop 48).take 4 = ["חֲבֵרַיָיא", "אָמְרֵי.", "עַל", "הָרִאשׁוֹנְה."] ∧
     (words.drop 62).take 3 = ["אֶלָּא", "עַל", "הָאַחֲרוֹנָה."]) ∧
    (hits.length = 2 ∧ (letters (words[hits.headD 0 + 3]?.getD "") = "האחרונה".toList) ∧ (letters (words[hits.getLast?.getD 0 + 3]?.getD "") = "הראשונה".toList))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yose-b-zevida» = true) ∧
    (((words.drop 28).take 1 = ["הִיכָּנֵס."] ∧
     (words.drop 32).take 3 = ["אֶלָּא", "עַל", "הָרִאשׁוֹנְה."] ∧
     (words.drop 58).take 1 = ["צֵא."] ∧
     (words.drop 62).take 3 = ["אֶלָּא", "עַל", "הָאַחֲרוֹנָה."]) ∧
    (28 < 32 ∧ 32 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 58 ∧ 58 < 62)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseReversedAttributions
