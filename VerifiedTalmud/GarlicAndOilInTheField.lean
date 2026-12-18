import VerifiedTalmud.Catalog
/-! 4:1:8. Compare two possible triggers for the field preparation rule, untithed garlic alone or either untithed ingredient. Both must reproduce the stated case of ordinary oil. The closing reversal is a question. Neither proposed rule is selected as the answer. -/
namespace Talmud.GarlicAndOilInTheField
open Catalog

def words : List String := ["תַּנֵּי", "הַשּׁוּם", "וְהַשִּׁחָלַיִים", "וְהַחַרְדָּל", "שֶׁשְּׁחָקוֹ", "בַשָּׂדֶה", "נִטְבְּלוּ", "עַד", "כְּדוֹן", "בְשׁוּם", "שֶׁל", "טֵבֵל", "שֶׁשְּׁחָקוֹ", "בְּשֶׁמֶן", "שֶׁל", "חוּלִין.", "שׁוּם", "שֶׁל", "חוּלִין", "שֶׁשְּׁחָקוֹ", "בְּשֶׁמֶן", "שֶׁל", "טֵבֵל."]

abbrev ingredient1796 (includeOil garlic oil : Bool) := garlic || (includeOil && oil)

theorem textualCase (i : Bool) :
    ((words.drop 0).take 7 = ["תַּנֵּי", "הַשּׁוּם", "וְהַשִּׁחָלַיִים", "וְהַחַרְדָּל", "שֶׁשְּׁחָקוֹ", "בַשָּׂדֶה", "נִטְבְּלוּ"] ∧
     (words.drop 7).take 9 = ["עַד", "כְּדוֹן", "בְשׁוּם", "שֶׁל", "טֵבֵל", "שֶׁשְּׁחָקוֹ", "בְּשֶׁמֶן", "שֶׁל", "חוּלִין."]) ∧
    (ingredient1796 i true false = true ∧ ingredient1796 i false false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (g o : Bool) :
    ((words.drop 16).take 7 = ["שׁוּם", "שֶׁל", "חוּלִין", "שֶׁשְּׁחָקוֹ", "בְּשֶׁמֶן", "שֶׁל", "טֵבֵל."]) ∧
    (ingredient1796 true g o ≠ ingredient1796 false g o ↔ g = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases o <;> decide

end Talmud.GarlicAndOilInTheField
