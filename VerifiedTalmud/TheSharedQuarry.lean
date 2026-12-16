import VerifiedTalmud.Catalog
/-! 3:4:3. Follow the aligned reading of empty as empty of stones. Limit the test to the permission stated here. The exception defeats this permission even when the opening itself was permitted. -/
namespace Talmud.TheSharedQuarry
open Catalog

def words : List String := ["תַּנֵי", "מַחְצֵב", "שֶׁבֵּינוֹ", "לְבֵין", "חֲבֵירוֹ", "וּפָתַח", "בּוֹ", "חֲבֵירוֹ", "בְּהֵיתֵר", "מוּתָּר.", "וְאִם", "הָיְתָה", "רֵיקָה", "אָסוּר."]

abbrev continue1198 (openedLawfully empty : Bool) := openedLawfully && !empty

theorem textualCase (e : Bool) :
    ((words.drop 1).take 13 = ["מַחְצֵב", "שֶׁבֵּינוֹ", "לְבֵין", "חֲבֵירוֹ", "וּפָתַח", "בּוֹ", "חֲבֵירוֹ", "בְּהֵיתֵר", "מוּתָּר.", "וְאִם", "הָיְתָה", "רֵיקָה", "אָסוּר."]) ∧
    (continue1198 true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    ((words.drop 5).take 9 = ["וּפָתַח", "בּוֹ", "חֲבֵירוֹ", "בְּהֵיתֵר", "מוּתָּר.", "וְאִם", "הָיְתָה", "רֵיקָה", "אָסוּר."]) ∧
    (continue1198 a true = continue1198 false true ∧ continue1198 a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheSharedQuarry
