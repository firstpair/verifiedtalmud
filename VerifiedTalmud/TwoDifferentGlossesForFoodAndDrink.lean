import VerifiedTalmud.Catalog
/-! 14:3:3. Compare the original pointed text. The first gloss supplies a transliterated term, the second appeals to ordinary meaning. The flag selects the drink clause. This is a lexical observation about the passage. -/
namespace Talmud.TwoDifferentGlossesForFoodAndDrink
open Catalog

def words : List String := ["אֲבָל", "אוֹכֵל", "הוּא", "אֶת", "יוֹעֶזֶר.", "פּוֹלִיטְרִיכוֹן.", "וְשׁוֹתֶה", "אַבּוּבְ", "רוֹעֶה.", "כִּשְׁמוּעוֹ."]

abbrev gloss1186 (drink : Bool) := if drink then words.drop 9 else (words.drop 5).take 1

theorem textualCase  :
    ((words.drop 0).take 6 = ["אֲבָל", "אוֹכֵל", "הוּא", "אֶת", "יוֹעֶזֶר.", "פּוֹלִיטְרִיכוֹן."] ∧
     (words.drop 6).take 4 = ["וְשׁוֹתֶה", "אַבּוּבְ", "רוֹעֶה.", "כִּשְׁמוּעוֹ."]) ∧
    (gloss1186 false ≠ gloss1186 true ∧ (gloss1186 false).length = 1 ∧ (gloss1186 true).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 6).take 4 = ["וְשׁוֹתֶה", "אַבּוּבְ", "רוֹעֶה.", "כִּשְׁמוּעוֹ."]) ∧
    (gloss1186 d = words.drop 9 ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoDifferentGlossesForFoodAndDrink
