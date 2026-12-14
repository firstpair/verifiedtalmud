import VerifiedTalmud.Catalog
/-! 1:3:20. Encode Tyre versus Sidon and caravan versus storehouse. Compare only the four cases in the opening contrast. With the seller type fixed, the same classification cannot work for both locations. The caravan example also distinguishes two stops on one route. -/
namespace Talmud.TyreSidonDemai
open Catalog

def words : List String := ["הַלּוֹקֵחַ", "מִן", "הַחֲמֶרֶת", "בְּצוֹר", "וּמִן", "הַמְגוֹרֶת", "בְּצִידָן", "חַיָיב", "הָא", "מִן", "הַמְגוֹרֶת", "בְּצוֹר", "וּמִן", "הַחֲמֶרֶת", "בְּצַידָן", "פָּטוּר.", "מֵחֲמוֹר", "יְחִידִי", "בְצוֹר.", "חֲמֶרֶת", "שֶׁנִּכְנְסָה", "לְצוֹר", "דֶּרֶךְ", "כְּזִיב.", "אִתָא", "חֲמֵי", "אִילּוּ", "עָמְדָה", "לָהּ", "בִּכְזִיב", "פְּטוּרָה", "עַכְשָׁיו", "שֶׁנִּכְנְסָה", "לְצוֹר", "חַיֶיבֶת."]

abbrev liable (tyre caravan : Bool) := tyre == caravan

theorem textualCase (a b c d : Bool) :
    ((words.drop 0).take 8 = ["הַלּוֹקֵחַ", "מִן", "הַחֲמֶרֶת", "בְּצוֹר", "וּמִן", "הַמְגוֹרֶת", "בְּצִידָן", "חַיָיב"] ∧
     (words.drop 8).take 8 = ["הָא", "מִן", "הַמְגוֹרֶת", "בְּצוֹר", "וּמִן", "הַחֲמֶרֶת", "בְּצַידָן", "פָּטוּר."]) ∧
    (liable a b = liable c d ↔ (a = c ↔ b = d)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem consequence (seller : Bool) :
    ((words.drop 26).take 9 = ["אִילּוּ", "עָמְדָה", "לָהּ", "בִּכְזִיב", "פְּטוּרָה", "עַכְשָׁיו", "שֶׁנִּכְנְסָה", "לְצוֹר", "חַיֶיבֶת."]) ∧
    (liable true seller ≠ liable false seller) := by
  refine ⟨by decide, ?_⟩
  cases seller <;> decide

end Talmud.TyreSidonDemai
