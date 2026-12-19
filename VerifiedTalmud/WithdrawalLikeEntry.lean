import VerifiedTalmud.Catalog
/-! 2:4:1. Liable. Withdrawal like entry. -/
namespace Talmud.WithdrawalLikeEntry
open Catalog

def words : List String := ["משנה:", "אֵי", "זוֹ", "הִיא", "מִצְוַת", "עֲשֵׂה", "שֶׁבַּנִּידָּה", "שֶׁחַיָּיבִין", "עָלֶיהָ.", "הָיָה", "מְשַׁמֵּשׁ", "עִם", "הַטְּהוֹרָה", "וְאָמְרָה", "לוֹ", "נִיטְמֵאתִי", "וּפֵרַשׁ", "מִיָּד", "חַיָּיב", "שֶׁיְּצִיאָתוֹ", "הֲנָיָיה", "לוֹ", "כְּבִיאָתוֹ:"]

abbrev liable4567 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 6 = ["וְאָמְרָה", "לוֹ", "נִיטְמֵאתִי", "וּפֵרַשׁ", "מִיָּד", "חַיָּיב"]) ∧
    (liable4567 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 4 = ["שֶׁיְּצִיאָתוֹ", "הֲנָיָיה", "לוֹ", "כְּבִיאָתוֹ:"]) ∧
    (liable4567 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithdrawalLikeEntry
