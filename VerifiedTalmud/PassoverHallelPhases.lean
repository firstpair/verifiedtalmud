import VerifiedTalmud.Catalog
/-! 9:3:1. Hold the phase fixed and compare the stated requirement for Hallel between first and second Passover. Across these four cases only eating the second offering lacks the specified obligation. -/
namespace Talmud.PassoverHallelPhases
open Catalog

def words : List String := ["משנה:", "מַה", "בֵּין", "פֶּסַח", "הָרִאשׁוֹן", "לַשֵּׁנִי.", "הָרִאשׁוֹן", "אָסוּר", "בְּבַל", "יֵרָאֶה", "וּבַל", "יִמָּצֵא.", "וְהַשֵּׁנִי", "מַצָּה", "וְחָמֵץ", "עִמּוֹ", "בַבָּיִת.", "הָרִאשׁוֹן", "טָעוּן", "הַלֵּל", "בַּאֲכִילָתוֹ", "וְהַשֵּׁנִי", "אֵינוֹ", "טָעוּן", "הַלֵּל", "בַּאֲכִילָתוֹ.", "זֶה", "וָזֶה", "טָעוּנִין", "הַלֵּל", "בַּעֲשִׂיָּתָן.", "וְנֶאֶכָלִין", "צָלִי", "עַל", "מַצָּה", "וּמְרוֹרִים", "וְדוֹחִין", "אֶת", "הַשַּׁבָּת:"]

abbrev hallel (second eating : Bool) := !second || !eating

theorem textualCase (e : Bool) :
    ((words.drop 17).take 9 = ["הָרִאשׁוֹן", "טָעוּן", "הַלֵּל", "בַּאֲכִילָתוֹ", "וְהַשֵּׁנִי", "אֵינוֹ", "טָעוּן", "הַלֵּל", "בַּאֲכִילָתוֹ."] ∧
     (words.drop 26).take 5 = ["זֶה", "וָזֶה", "טָעוּנִין", "הַלֵּל", "בַּעֲשִׂיָּתָן."]) ∧
    (hallel false e ≠ hallel true e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s e : Bool) :
    ((words.drop 26).take 5 = ["זֶה", "וָזֶה", "טָעוּנִין", "הַלֵּל", "בַּעֲשִׂיָּתָן."]) ∧
    (hallel s e = false ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.PassoverHallelPhases
