import VerifiedTalmud.Catalog
/-! 8:1:4. The flag says whether the poor have gone through. They are desirable and all come at once. -/
namespace Talmud.AfterThePoorPass
open Catalog

def words : List String := ["בְּפֶרֶט", "וּבְעוֹלֵלוֹת", "מִשֶּׁיֵּלְכוּ", "הָעֲנִיִים", "בַּכֶּרֶם", "וְיָבוֹאוּ.", "וְלָא", "תַנֵּינָן", "נְמוּשׁוֹת", "עַל", "יְדֵי", "שֶׁהֵן", "חֲבִיבִין", "הֵן", "בָּאִין", "עַל", "אָתָר."]

abbrev permitted2980 (poorPassed : Bool) : Bool := poorPassed

theorem textualCase  :
    ((words.drop 0).take 6 = ["בְּפֶרֶט", "וּבְעוֹלֵלוֹת", "מִשֶּׁיֵּלְכוּ", "הָעֲנִיִים", "בַּכֶּרֶם", "וְיָבוֹאוּ."]) ∧
    (permitted2980 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["וְלָא", "תַנֵּינָן", "נְמוּשׁוֹת"]) ∧
    (permitted2980 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfterThePoorPass
