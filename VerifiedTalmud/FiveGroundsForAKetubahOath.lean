import VerifiedTalmud.Catalog
/-! 9:7:1. Compare the first two grounds without an oath or any collection-related trigger. The witness testifies to prior payment. Treat each setting as independently sufficient to require an oath. Removal of this obstacle does not guarantee recovery. -/
namespace Talmud.FiveGroundsForAKetubahOath
open Catalog

def words : List String := ["משנה:", "הַפּוֹגֶמֶת", "כְּתוּבָּתָהּ", "לֹא", "תִיפָּרַע", "אֶלָּא", "בִשְׁבוּעָה.", "עֵד", "אֶחָד", "מֵעִידָהּ", "שֶׁהִיא", "פְרוּעָה", "לֹא", "תִיפָּרַע", "אֶלָּא", "בִשְׁבוּעָה.", "מִנִּיכְסֵי", "יְתוֹמִים", "וּמִנְּכָסִים", "מְשׁוּעְבָּדִין", "וְשֶׁלֹּא", "בְּפָנָיו", "לֹא", "תִיפָּרַע", "אֶלָּא", "בִשְׁבוּעָה."]

abbrev oath1078 (part witness heirs pledged absent : Bool) := part || witness || heirs || pledged || absent
abbrev barred1078 (trigger sworn : Bool) := trigger && !sworn

theorem textualCase (p : Bool) :
    ((words.drop 1).take 15 = ["הַפּוֹגֶמֶת", "כְּתוּבָּתָהּ", "לֹא", "תִיפָּרַע", "אֶלָּא", "בִשְׁבוּעָה.", "עֵד", "אֶחָד", "מֵעִידָהּ", "שֶׁהִיא", "פְרוּעָה", "לֹא", "תִיפָּרַע", "אֶלָּא", "בִשְׁבוּעָה."]) ∧
    (oath1078 p true false false false ≠ oath1078 p false false false false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h p a s : Bool) :
    ((words.drop 16).take 10 = ["מִנִּיכְסֵי", "יְתוֹמִים", "וּמִנְּכָסִים", "מְשׁוּעְבָּדִין", "וְשֶׁלֹּא", "בְּפָנָיו", "לֹא", "תִיפָּרַע", "אֶלָּא", "בִשְׁבוּעָה."]) ∧
    (barred1078 (oath1078 false false h p a) s = true ↔ (h = true ∨ p = true ∨ a = true) ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> cases a <;> cases s <;> decide

end Talmud.FiveGroundsForAKetubahOath
