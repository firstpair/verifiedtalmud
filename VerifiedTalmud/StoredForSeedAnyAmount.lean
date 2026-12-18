import VerifiedTalmud.Catalog
/-! 10:1:1. The flag says whether he stored it. Only for the standard measure. -/
namespace Talmud.StoredForSeedAnyAmount
open Catalog

def words : List String := ["משנה:", "הַמַּצְנִיעַ", "לְזֶרַע", "לְדוּגְמָא", "וְלִרְפוּאָה", "הוֹצִיאוֹ", "בַשַּׁבָּת", "חַיָיב", "עָלָיו", "בְּכָל", "שֶׁהוּא.", "וְכָל", "אָדָם", "אֵין", "חַיָיבִין", "עָלָיו", "אֶלָּא", "כְשִׁעוּרוֹ.", "חָזַר", "וְהִכְנִיסוֹ", "אֵינוֹ", "חַיָיב", "עָלָיו", "אֶלָּא", "כְשִׁיעוּרוֹ:"]

abbrev threshold3144 (storedIt : Bool) (q : Nat) : Bool := storedIt || q ≥ 1

theorem textualCase  :
    ((words.drop 1).take 10 = ["הַמַּצְנִיעַ", "לְזֶרַע", "לְדוּגְמָא", "וְלִרְפוּאָה", "הוֹצִיאוֹ", "בַשַּׁבָּת", "חַיָיב", "עָלָיו", "בְּכָל", "שֶׁהוּא."]) ∧
    (threshold3144 true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["וְכָל", "אָדָם", "אֵין", "חַיָיבִין", "עָלָיו", "אֶלָּא", "כְשִׁעוּרוֹ."]) ∧
    (threshold3144 false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoredForSeedAnyAmount
