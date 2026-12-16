import VerifiedTalmud.Catalog
/-! 3:7:1. Combine the recipient and couch requirements only. Transport is a separate question. Use the four acts in the closing contrast. The retained list preserves the order of standing, consoling and dismissing. -/
namespace Talmud.TheFirstMealAndTheConsolationLine
open Catalog

def words : List String := ["משנה:", "אֵין", "קוֹרְעִין", "וְלֹא", "חוֹלְצִין", "וְאֵין", "מַבְרִין", "אֶלָּא", "קְרוֹבָיו", "שֶׁל", "מֵת.", "וְאֵין", "מַבְרִין", "אֶלָּא", "עַל", "מִיטּוֹת", "זְקוּפוֹת", "וְאֵין", "מוֹלִיכִין", "לְבֵית", "הָאֵבֶל", "לֹא", "בַּטַּבֻּלָא", "וְלֹא", "בָאִסְקוּטֶלָּא", "וְלֹא", "בַקָּנוֹן", "אֶלָּא", "בַסַּלִּים.", "וְאֵין", "אוֹמְרִים", "בִּרְכַּת", "אֲבֵלִים", "בַּמּוֹעֵד", "אֲבָל", "עוֹמְדִין", "בַּשּׁוּרָה", "וּמְנַחֲמִין", "וּפוֹטְרִין", "אֶת", "הָרַבִּים:"]

abbrev meal1126 (relative upright : Bool) := relative && upright
inductive Rite1126 where
  | blessing | line | console | dismiss
  deriving DecidableEq
open Rite1126
abbrev retained1126 := [line,console,dismiss]

theorem textualCase (r u : Bool) :
    ((words.drop 1).take 10 = ["אֵין", "קוֹרְעִין", "וְלֹא", "חוֹלְצִין", "וְאֵין", "מַבְרִין", "אֶלָּא", "קְרוֹבָיו", "שֶׁל", "מֵת."] ∧
     (words.drop 11).take 6 = ["וְאֵין", "מַבְרִין", "אֶלָּא", "עַל", "מִיטּוֹת", "זְקוּפוֹת"]) ∧
    (meal1126 r u = false ↔ r = false ∨ u = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases u <;> decide

theorem consequence (r : Rite1126) :
    ((words.drop 29).take 12 = ["וְאֵין", "אוֹמְרִים", "בִּרְכַּת", "אֲבֵלִים", "בַּמּוֹעֵד", "אֲבָל", "עוֹמְדִין", "בַּשּׁוּרָה", "וּמְנַחֲמִין", "וּפוֹטְרִין", "אֶת", "הָרַבִּים:"]) ∧
    (r ∈ retained1126 ↔ r ≠ blessing) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheFirstMealAndTheConsolationLine
