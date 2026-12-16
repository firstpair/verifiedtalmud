import VerifiedTalmud.Catalog
/-! 4:4:14. The giver is a gentile in both examples. Match ḥallah with the Land and heave with outside it. The predicate records the two named cases alone. The notice that the gift is unnecessary leaves open a voluntary gift. Either class of priest may receive it in the two specified cases. -/
namespace Talmud.TwoVoluntaryGiftsAndTheirRecipients
open Catalog

def words : List String := ["תַּנִּי", "חַלַּת", "הַגּוֹי", "בָּאָרֶץ", "וּתְרוּמַת", "הַגּוֹי", "בְּחוּץ", "לָאָרֶץ", "מוֹדִיעִין", "אוֹתוֹ", "שֶׁאֵינוֹ", "צָרִיךְ", "וְאוֹכֵל", "וְנִיתֶּנֶּת", "לְכָל", "כֹּהֵן", "בֵּין", "לְכֹהֵן", "חָבֵר", "בֵּין", "לְכֹהֵן", "עַם", "הָאָרֶץ."]

abbrev pair1038 (hallah inLand : Bool) := hallah == inLand
abbrev listed1038 (hallah inLand priest fellow : Bool) := pair1038 hallah inLand && priest && (fellow || !fellow)

theorem textualCase (h l : Bool) :
    ((words.drop 1).take 7 = ["חַלַּת", "הַגּוֹי", "בָּאָרֶץ", "וּתְרוּמַת", "הַגּוֹי", "בְּחוּץ", "לָאָרֶץ"] ∧
     (words.drop 8).take 4 = ["מוֹדִיעִין", "אוֹתוֹ", "שֶׁאֵינוֹ", "צָרִיךְ"]) ∧
    (pair1038 h l = true ↔ (h = true ∧ l = true) ∨ (h = false ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (h l : Bool) :
    ((words.drop 13).take 10 = ["וְנִיתֶּנֶּת", "לְכָל", "כֹּהֵן", "בֵּין", "לְכֹהֵן", "חָבֵר", "בֵּין", "לְכֹהֵן", "עַם", "הָאָרֶץ."]) ∧
    (listed1038 h l true true = listed1038 h l true false ∧ listed1038 h l true false = pair1038 h l) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

end Talmud.TwoVoluntaryGiftsAndTheirRecipients
