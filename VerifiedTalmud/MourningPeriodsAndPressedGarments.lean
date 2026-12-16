import VerifiedTalmud.Catalog
/-! 3:8:6. Use completed days and completed months as supplied calendar counts. No fixed number of days per month is assumed. Compare already pressed wool and linen. Newness qualifies wool and whiteness qualifies linen. -/
namespace Talmud.MourningPeriodsAndPressedGarments
open Catalog

def words : List String := ["עַל", "כָּל", "הַמֵּתִים", "הוּא", "אָסוּר", "בְּגִיהוּץ", "עַד", "שְׁלֹשִׁים.", "עַל", "אָבִיו", "וְעַל", "אִמּוֹ", "עַד", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ.", "אֵי", "זֶהוּ", "גִיהוּץ.", "כְּלֵי", "צֶמֶר", "מְגוּהָצִין", "חָדָשִׁים", "וּכְלֵי", "פִשְׁתּן", "מְגוּהָצִין", "לְבָנִים."]

abbrev within1127 (parent : Bool) (days months : Nat) := if parent then months < 12 else days < 30
abbrev garment1127 (wool fresh white : Bool) := if wool then fresh else white

theorem textualCase (d m : Nat) :
    ((words.drop 0).take 16 = ["עַל", "כָּל", "הַמֵּתִים", "הוּא", "אָסוּר", "בְּגִיהוּץ", "עַד", "שְׁלֹשִׁים.", "עַל", "אָבִיו", "וְעַל", "אִמּוֹ", "עַד", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ."]) ∧
    (¬ within1127 false d m ∧ within1127 true d m ↔ 30 ≤ d ∧ m < 12) := by
  refine ⟨by decide, ?_⟩
  simp [within1127]

theorem consequence (f w : Bool) :
    ((words.drop 16).take 11 = ["אֵי", "זֶהוּ", "גִיהוּץ.", "כְּלֵי", "צֶמֶר", "מְגוּהָצִין", "חָדָשִׁים", "וּכְלֵי", "פִשְׁתּן", "מְגוּהָצִין", "לְבָנִים."]) ∧
    (garment1127 true f w ≠ garment1127 false f w ↔ f ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.MourningPeriodsAndPressedGarments
