import VerifiedTalmud.Catalog
/-! 5:7:2. Compare elapsed whole weeks with the inclusive limits, two for the House of Shammai and one for the House of Hillel. Read the alternatives as separate ways of deriving a week each. Adding them would instead give the rival duration. -/
namespace Talmud.TwoAnalogiesForTheShorterVowPeriod
open Catalog

def words : List String := ["הלכה:", "הַמַּדִיר", "אֶת", "אִשְׁתּוֹ", "מִתַּשְׁמִישׁ", "הַמִּטָּה", "כול׳.", "בֵּית", "שַׁמַּי", "אוֹמְרִים.", "שְׁתֵּי", "שַׁבָּתוֹת", "כִּימֵי", "לֵידַת", "נְקֵיבָה.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "שַׁבָּת", "אֶחָד", "כִּימֵי", "לֵידַת", "זָכָר", "אוֹ", "כִּימֵי", "נִדָּתָהּ."]

def weeks1072 (shammai : Bool) := if shammai then 2 else 1
abbrev within1072 (s : Bool) (weeks : Nat) := weeks ≤ weeks1072 s

theorem textualCase (w : Nat) :
    ((words.drop 7).take 19 = ["בֵּית", "שַׁמַּי", "אוֹמְרִים.", "שְׁתֵּי", "שַׁבָּתוֹת", "כִּימֵי", "לֵידַת", "נְקֵיבָה.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "שַׁבָּת", "אֶחָד", "כִּימֵי", "לֵידַת", "זָכָר", "אוֹ", "כִּימֵי", "נִדָּתָהּ."]) ∧
    (within1072 true w ∧ ¬ within1072 false w ↔ w = 2) := by
  refine ⟨by decide, ?_⟩
  simp [within1072, weeks1072] <;> omega

theorem consequence  :
    ((words.drop 15).take 11 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים.", "שַׁבָּת", "אֶחָד", "כִּימֵי", "לֵידַת", "זָכָר", "אוֹ", "כִּימֵי", "נִדָּתָהּ."]) ∧
    (weeks1072 false + weeks1072 false = weeks1072 true ∧ weeks1072 false ≠ weeks1072 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAnalogiesForTheShorterVowPeriod
