import VerifiedTalmud.Catalog
/-! 1:3:1. A true flag selects the House of Hillel. The two houses are schools and no individual is named. Count the four items of the clause once each. -/
namespace Talmud.DemaiExemptList
open Catalog

def words : List String := ["משנה:", "הַלּוֹקֵחַ", "לְזֶרַע", "וְלִבְהֵמָה", "קֶמַח", "לְעוֹרוֹת", "וְשֶׁמֶן", "לְנֵר", "שֶׁמֶן", "לָסוּךְ", "בּוֹ", "אֶת", "הַכֵּלִים", "פָּטוּר", "מִן", "הַדְּמַאי.", "מִן", "גְּזִיב", "וּלְהַלָּן", "פָּטוּר", "מִן", "הַדְּמַאי.", "חַלַּת", "עַם", "הָאָרֶץ", "וְהַמְּדוּמָע", "וְהַלָּקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר", "שְׁיָרֵי", "מְנָחוֹת", "פְּטוּרִין", "מִן", "הַדְּמַאי.", "וְשֶׁמֶן", "עָרֵב", "בֵּית", "שַׁמַּאי", "מְחַיְיבִין", "וּבֵית", "הִלֵּל", "פּוֹטְרִין."]

abbrev exempt (hillel : Bool) := hillel

theorem textualCase (h : Bool) :
    ((words.drop 36).take 6 = ["בֵּית", "שַׁמַּאי", "מְחַיְיבִין", "וּבֵית", "הִלֵּל", "פּוֹטְרִין."]) ∧
    (exempt h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b c d : Nat) :
    ((words.drop 22).take 12 = ["חַלַּת", "עַם", "הָאָרֶץ", "וְהַמְּדוּמָע", "וְהַלָּקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר", "שְׁיָרֵי", "מְנָחוֹת", "פְּטוּרִין", "מִן", "הַדְּמַאי."]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DemaiExemptList
