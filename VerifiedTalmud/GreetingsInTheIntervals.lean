import VerifiedTalmud.Catalog
/-! 1:8:4. Record only the stated concession on the Ninth of Av. Unlisted combinations receive no ruling in this model. Keep this test within the Ninth of Av comparison. The closing answer gives the original teaching a separate use on intervening days. -/
namespace Talmud.GreetingsInTheIntervals
open Catalog

def words : List String := ["(בִּשְׁאֵילַת", "שָׁלוֹם)", "[הֲלָכָה", "ט׳.]", "לֹא", "כֵן", "תַּנֵּי.", "אֵין", "שׁוֹאֲלִין", "בִּשְׁלוֹם", "חֲבֵירִים", "בְּתִשְׁעָה", "בְאַב.", "אֲבָל", "מֵשִׁיבִין", "אֶת", "הָהֶדְיוֹטוֹת", "בְשָׂפָה", "רָפָה.", "לְיָמִים", "שֶׁבֵּנְתַיִים", "נִצְרְכָה."]

abbrev reply1826 (initiating fellow gentle : Bool) := !initiating && !fellow && gentle

theorem textualCase (i f g : Bool) :
    ((words.drop 7).take 12 = ["אֵין", "שׁוֹאֲלִין", "בִּשְׁלוֹם", "חֲבֵירִים", "בְּתִשְׁעָה", "בְאַב.", "אֲבָל", "מֵשִׁיבִין", "אֶת", "הָהֶדְיוֹטוֹת", "בְשָׂפָה", "רָפָה."]) ∧
    (reply1826 i f g = true ↔ i = false ∧ f = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> cases g <;> decide

theorem consequence (i f : Bool) :
    ((words.drop 13).take 9 = ["אֲבָל", "מֵשִׁיבִין", "אֶת", "הָהֶדְיוֹטוֹת", "בְשָׂפָה", "רָפָה.", "לְיָמִים", "שֶׁבֵּנְתַיִים", "נִצְרְכָה."]) ∧
    (reply1826 i f true ≠ reply1826 i f false ↔ i = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

end Talmud.GreetingsInTheIntervals
