import VerifiedTalmud.Catalog
/-! 6:2:13. Contrast the stipulated four or five years with permanence, holding the power of disposition fixed. In the two examples a limited term alone cannot supply missing authority to grant the rights. -/
namespace Talmud.TheTermAndThePowerToAssign
open Catalog

def words : List String := ["יִשְׂרָאֵל", "שֶׁמָּכַר", "שָׂדֶה", "לְכֹהֵן", "וְאָמַר", "לוֹ", "עַל", "מְנָת", "שֶׁיְּהוּ", "הַמַּעְשְׂרוֹת", "שֶׁלּוֹ", "אַרְבַּע", "וְחָמֵשׁ", "שָׁנִים", "מוּתָּר.", "לְעוֹלָם", "אָסוּר", "שֶׁאֵין", "כֹּהֵן", "עוֹשֶׂה", "כֹהֵן.", "כֹּהֵן", "שֶׁמָּכַר", "שָׂדֶה", "לְיִשְׂרָאֵל", "וְאָמַר", "לוֹ", "עַל", "מְנָת", "שֶׁיְּהוּ", "הַמַּעְשְׂרוֹת", "שֶׁלָּךְ", "אַרְבַּע", "אוֹ", "חָמֵשׁ", "שָׁנִים", "אָסוּר.", "הָכָא", "אַתְּ", "אָמַר", "מוּתָּר.", "וְהָכָא", "אַתְּ", "אָמַר", "אָסוּר.", "כַּאן", "זִיכֵּהוּ", "בַדָּבָר", "שֶׁהוּא", "בִרְשׁוּתוֹ.", "וְכַאן", "זִיכֵּהוּ", "בַדָּבָר", "שֶׁאֵינוֹ", "בִרְשׁוּתוֹ."]

abbrev assign370 (controls perpetual : Bool) := controls && !perpetual

theorem textualCase  :
    ((words.drop 11).take 6 = ["אַרְבַּע", "וְחָמֵשׁ", "שָׁנִים", "מוּתָּר.", "לְעוֹלָם", "אָסוּר"]) ∧
    (assign370 true false = true ∧ assign370 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 45).take 5 = ["כַּאן", "זִיכֵּהוּ", "בַדָּבָר", "שֶׁהוּא", "בִרְשׁוּתוֹ."] ∧
     (words.drop 50).take 5 = ["וְכַאן", "זִיכֵּהוּ", "בַדָּבָר", "שֶׁאֵינוֹ", "בִרְשׁוּתוֹ."]) ∧
    (assign370 true p ≠ assign370 false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheTermAndThePowerToAssign
