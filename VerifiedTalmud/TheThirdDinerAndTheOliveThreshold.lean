import VerifiedTalmud.Catalog
/-! 7:1:1. Start with two eligible diners. Measure both quantities in the same units. At the threshold the waiter completes the group, while any smaller portion fails. For first tithe test removal of the heave. For second tithe and dedicated food test redemption. Count each as a separate possible third diner with other conditions fixed. -/
namespace Talmud.TheThirdDinerAndTheOliveThreshold
open Catalog

def words : List String := ["משנה:", "שְׁלֹשָׁה", "שֶׁאָכְלוּ", "כְּאַחַת", "חַיָיבִין", "לְזַמֵּן.", "אָכַל", "דְּמַאי", "וּמַעֲשֵׂר", "רִאשׁוֹן", "שֶׁנִּיטְּלָה", "תְרוּמָתוֹ", "וּמַעֲשֵׂר", "שֵׁנִי", "וְהֶקְדֵּשׁ", "שֶׁנִּיפְדּוּ", "וְהַשַּׁמָּשׁ", "שֶׁאָכַל", "כְּזַיִת", "וְהַכּוּתִי", "מְזַמְּנִין", "עֲלֵיהֶן.", "אֲבָל", "אִם", "אָכַל", "טֵבֵל", "וּמַעֲשֵׂר", "רִאשׁוֹן", "שֶׁלֹּא", "נִיטְּלָה", "תְרוּמָתוֹ", "וּמַעֲשֵׂר", "שֵׁנִי", "וְהֶקְדֵּשׁ", "שֶׁלֹּא", "נִיפְדּוּ", "וְהַשַּׁמָּשׁ", "שֶׁאָכַל", "פָּחוֹת", "מִכְּזַיִת", "וְהַנָּכְרִי", "אֵין", "מְזַמְּנִין", "עֲלֵיהֶן."]

abbrev third1021 (qualifies : Bool) := 3 ≤ 2 + (if qualifies then 1 else 0)
abbrev waiter1021 (portion olive : Nat) := decide (olive ≤ portion)

theorem textualCase (p o : Nat) :
    ((words.drop 1).take 5 = ["שְׁלֹשָׁה", "שֶׁאָכְלוּ", "כְּאַחַת", "חַיָיבִין", "לְזַמֵּן."] ∧
     (words.drop 16).take 3 = ["וְהַשַּׁמָּשׁ", "שֶׁאָכַל", "כְּזַיִת"] ∧
     (words.drop 36).take 8 = ["וְהַשַּׁמָּשׁ", "שֶׁאָכַל", "פָּחוֹת", "מִכְּזַיִת", "וְהַנָּכְרִי", "אֵין", "מְזַמְּנִין", "עֲלֵיהֶן."]) ∧
    (third1021 (waiter1021 p o) ↔ o ≤ p) := by
  refine ⟨by decide, ?_⟩
  by_cases h : o ≤ p <;> simp [waiter1021, third1021, h]

theorem consequence (removed redeemed : Bool) :
    ((words.drop 8).take 8 = ["וּמַעֲשֵׂר", "רִאשׁוֹן", "שֶׁנִּיטְּלָה", "תְרוּמָתוֹ", "וּמַעֲשֵׂר", "שֵׁנִי", "וְהֶקְדֵּשׁ", "שֶׁנִּיפְדּוּ"] ∧
     (words.drop 26).take 10 = ["וּמַעֲשֵׂר", "רִאשׁוֹן", "שֶׁלֹּא", "נִיטְּלָה", "תְרוּמָתוֹ", "וּמַעֲשֵׂר", "שֵׁנִי", "וְהֶקְדֵּשׁ", "שֶׁלֹּא", "נִיפְדּוּ"]) ∧
    ((third1021 removed ↔ removed = true) ∧ (third1021 redeemed ↔ redeemed = true)) := by
  refine ⟨by decide, ?_⟩
  cases removed <;> cases redeemed <;> decide

end Talmud.TheThirdDinerAndTheOliveThreshold
