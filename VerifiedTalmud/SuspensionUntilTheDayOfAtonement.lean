import VerifiedTalmud.Catalog
/-! 8:6:1. Restrict the model to the closing distinction between minor and severe offenses. Leave the separate clauses about offerings and death outside the test. Keep repentance fixed across the two observations. The classification concerns the stated case alone. -/
namespace Talmud.SuspensionUntilTheDayOfAtonement
open Catalog

def words : List String := ["משנה:", "חַטָּאת", "וְאָשָׁם", "וַדַּאי", "מְכַפְּרִין.", "מִיתָה", "וְיוֹם", "הַכִּיפּוּרִים", "מְכַפְּרִין", "עִם", "הַתְּשׁוּבָה.", "הַתְּשׁוּבָה", "מְכַפֶּרֶת", "עַל", "עֲבֵירוֹת", "הַקַּלּוֹת", "עַל", "עֲשֵׂה", "וְעַל", "לֹא", "תַעֲשֶׂה.", "וְעַל", "הַחֲמוּרוֹת", "הִיא", "תוֹלָה", "עַד", "שֶׁיָּבוֹא", "יוֹם", "הַכִּיפּוּרִים", "וִיכַפֵּר:"]

abbrev atoned1868 (severe repent day : Bool) := repent && (!severe || day)
abbrev suspended1868 (severe repent day : Bool) := severe && repent && !day

theorem textualCase (s r d : Bool) :
    ((words.drop 11).take 5 = ["הַתְּשׁוּבָה", "מְכַפֶּרֶת", "עַל", "עֲבֵירוֹת", "הַקַּלּוֹת"] ∧
     (words.drop 21).take 9 = ["וְעַל", "הַחֲמוּרוֹת", "הִיא", "תוֹלָה", "עַד", "שֶׁיָּבוֹא", "יוֹם", "הַכִּיפּוּרִים", "וִיכַפֵּר:"]) ∧
    ((atoned1868 s r d ≠ suspended1868 s r d) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> cases d <;> decide

theorem consequence (s r : Bool) :
    ((words.drop 21).take 9 = ["וְעַל", "הַחֲמוּרוֹת", "הִיא", "תוֹלָה", "עַד", "שֶׁיָּבוֹא", "יוֹם", "הַכִּיפּוּרִים", "וִיכַפֵּר:"]) ∧
    (atoned1868 s r false ≠ atoned1868 s r true ↔ suspended1868 s r false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.SuspensionUntilTheDayOfAtonement
