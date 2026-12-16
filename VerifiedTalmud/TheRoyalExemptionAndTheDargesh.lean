import VerifiedTalmud.Catalog
/-! 2:4:2. Hold the furnishing within the rule. Compare the king with an ordinary mourner subject to that obligation. The king’s exemption yields the same result under either classification, so his exemption cannot decide the scope of the object rule by itself. -/
namespace Talmud.TheRoyalExemptionAndTheDargesh
open Catalog

def words : List String := ["הלכה:", "מֵת", "לוֹ", "מֵת", "אֵינוֹ", "יוֹצֵא", "מִפֶּתַח", "פַּלָטוֹרִין", "שֶׁלּוֹ.", "הָדָא", "אָמְרָה.", "דַּרְגֵּשׁ", "יֵשׁ", "בּוֹ", "מִשּׁוּם", "כְּפִיַית", "הַמִּיטָּה.", "הַמֶּלֶךְ", "אֵינוֹ", "חַיָיב", "בִּכְפִיַית", "הַמִּיטָּה."]

abbrev turn1169 (included king : Bool) := included && !king

theorem textualCase (k : Bool) :
    ((words.drop 11).take 11 = ["דַּרְגֵּשׁ", "יֵשׁ", "בּוֹ", "מִשּׁוּם", "כְּפִיַית", "הַמִּיטָּה.", "הַמֶּלֶךְ", "אֵינוֹ", "חַיָיב", "בִּכְפִיַית", "הַמִּיטָּה."]) ∧
    (turn1169 true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (i : Bool) :
    ((words.drop 17).take 5 = ["הַמֶּלֶךְ", "אֵינוֹ", "חַיָיב", "בִּכְפִיַית", "הַמִּיטָּה."]) ∧
    (turn1169 i true = turn1169 (!i) true ∧ turn1169 i false ≠ turn1169 (!i) false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheRoyalExemptionAndTheDargesh
