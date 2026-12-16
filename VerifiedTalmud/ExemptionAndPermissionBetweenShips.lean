import VerifiedTalmud.Catalog
/-! 11:5:1. First coordinate is liability for throwing between the ships, second is permission to carry. Separate the acts. Use the aligned wording surrounded. The negative answer is restricted to the untied case under discussion. -/
namespace Talmud.ExemptionAndPermissionBetweenShips
open Catalog

def words : List String := ["משנה:", "הַזּוֹרֵק", "מִן", "הַיָּם", "לַיַּבָּשָׁה", "וּמִן", "הַיִּבָּשָׁה", "לַיָּם", "וּמִן", "הַיָּם", "לַסְּפִינָה", "וּמִן", "הַסְּפִינָה", "לַיָּם", "וּמִן", "הַסְּפִינָה", "לַחֲבֶירְתָּהּ", "פָּטוּר.", "סְפִינוֹת", "קְשׁוּרוֹת", "זוֹ", "בָזוֹ", "מְטַלְטְלִין", "מִזּוֹ", "לָזוֹ", "אִם", "אֵינָן", "קְשׁוּרוֹת", "אַף", "עַל", "פִּי", "שֶׁמּוּקָּפוֹת", "אֵין", "מְטַלְטְלִין", "מִזּוֹ", "לָזוֹ:"]

abbrev carry1185 (tied _surrounded : Bool) := tied
abbrev ship1185 (tied surrounded : Bool) := (false,carry1185 tied surrounded)

theorem textualCase (t s : Bool) :
    ((words.drop 14).take 4 = ["וּמִן", "הַסְּפִינָה", "לַחֲבֶירְתָּהּ", "פָּטוּר."] ∧
     (words.drop 18).take 7 = ["סְפִינוֹת", "קְשׁוּרוֹת", "זוֹ", "בָזוֹ", "מְטַלְטְלִין", "מִזּוֹ", "לָזוֹ"]) ∧
    (ship1185 t s = (false,true) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 25).take 11 = ["אִם", "אֵינָן", "קְשׁוּרוֹת", "אַף", "עַל", "פִּי", "שֶׁמּוּקָּפוֹת", "אֵין", "מְטַלְטְלִין", "מִזּוֹ", "לָזוֹ:"]) ∧
    (ship1185 false s = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ExemptionAndPermissionBetweenShips
