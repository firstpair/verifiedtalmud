import VerifiedTalmud.Catalog
/-! 7:1:14. Read for himself as an exclusive limitation contrasting the two purposes. The conclusion then excludes goodwill. Without the limiting force assigned to for himself, either answer is logically consistent with the example. -/
namespace Talmud.DyeingForOneselfAndGoodwill
open Catalog

def words : List String := ["מַַהוּ", "לִצְבּוֹעַ", "בְּטוֹבַת", "הֲנַיָיה.", "מִן", "מַה", "דְתַנֵּי", "הַשְּׁלֹשׁוּשִׁית", "וַחַלְבִצִין", "הַתֵּגָּר", "עוֹשֶׂה", "לְעַצְמוֹ", "הָדָא", "אָמְרָה", "שֶׁאָסוּר", "לִצְבּוֹעַ", "בְּטוֹבַת", "הֲנַיָיה."]

abbrev evidence71 (own goodwill exclusive : Bool) := own = true ∧ (exclusive = true → goodwill = false)

theorem textualCase (g : Bool) :
    ((words.drop 9).take 3 = ["הַתֵּגָּר", "עוֹשֶׂה", "לְעַצְמוֹ"] ∧
     (words.drop 12).take 6 = ["הָדָא", "אָמְרָה", "שֶׁאָסוּר", "לִצְבּוֹעַ", "בְּטוֹבַת", "הֲנַיָיה."]) ∧
    (evidence71 true g true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 0).take 4 = ["מַַהוּ", "לִצְבּוֹעַ", "בְּטוֹבַת", "הֲנַיָיה."] ∧
     (words.drop 9).take 3 = ["הַתֵּגָּר", "עוֹשֶׂה", "לְעַצְמוֹ"]) ∧
    (evidence71 true true false ∧ evidence71 true false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DyeingForOneselfAndGoodwill
