import VerifiedTalmud.Catalog
/-! 3:10:1. Hold the two compensatory components fixed and compare with their sum plus the fine. For positive principal all three multiples exceed the damage. The general exclusion gives only a sufficient ground for withholding an award on admission. -/
namespace Talmud.AdmissionSeparatesLossFromPenalty
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "פִּיתִּיתִי", "אֶת", "בִּתּוֹ", "שֶׁלִּפְלוֹנִי", "מְשַׁלֵּם", "בּוֹשֶׁת", "וּפְגָם", "עַל", "פִּי", "עַצְמוֹ", "וְאֵינוֹ", "מְשַׁלֵּם", "קְנָס.", "הָאוֹמֵר", "גָּנַבְתִּי", "וְטָבַחְתִי", "וּמָכַרְתִי", "מְשַׁלֵּם", "אֶת", "הַקֶּרֶן", "עַל", "פִּי", "עַצְמוֹ", "וְאֵין", "מְשַׁלֵּם", "לֹא", "תַשְׁלוּמֵי", "כֶפֶל", "וְלֹא", "תַשְׁלוּמֵי", "אַרְבָּעָה", "וַחֲמִישָּׁה.", "הֵמִית", "שׁוֹרִי", "אֶת", "פְּלוֹנִי", "אוֹ", "שׁוֹרוֹ", "שֶׁלִּפְלוֹנִי", "הֲרֵי", "זֶה", "מְשַׁלֵּם", "עַל", "פִּי", "עַצְמוֹ.", "הֵמִית", "שׁוֹרִי", "עַבְדּוֹ", "שֶׁלִּפְלוֹנִי", "אֵינוֹ", "מְשַׁלֵּם", "עַל", "פִּי", "עַצְמוֹ.", "זֶה", "הַכְּלָל", "כָּל", "הַמְשַׁלֵּם", "יוֹתֵר", "עַל", "מַה", "שֶׁהִזִּיק", "אֵינוֹ", "מְשַׁלֵּם", "עַל", "פִּי", "עַצְמוֹ."]

abbrev confession1067 (shame loss _fine : Nat) := shame + loss
abbrev excess1067 (loss award : Nat) := loss < award

theorem textualCase (s d f : Nat) :
    ((words.drop 6).take 9 = ["מְשַׁלֵּם", "בּוֹשֶׁת", "וּפְגָם", "עַל", "פִּי", "עַצְמוֹ", "וְאֵינוֹ", "מְשַׁלֵּם", "קְנָס."]) ∧
    (confession1067 s d f < s + d + f ↔ 0 < f) := by
  refine ⟨by decide, ?_⟩
  unfold confession1067
  omega

theorem consequence (p : Nat) :
    ((words.drop 19).take 15 = ["מְשַׁלֵּם", "אֶת", "הַקֶּרֶן", "עַל", "פִּי", "עַצְמוֹ", "וְאֵין", "מְשַׁלֵּם", "לֹא", "תַשְׁלוּמֵי", "כֶפֶל", "וְלֹא", "תַשְׁלוּמֵי", "אַרְבָּעָה", "וַחֲמִישָּׁה."] ∧
     (words.drop 58).take 11 = ["כָּל", "הַמְשַׁלֵּם", "יוֹתֵר", "עַל", "מַה", "שֶׁהִזִּיק", "אֵינוֹ", "מְשַׁלֵּם", "עַל", "פִּי", "עַצְמוֹ."]) ∧
    (0 < p → ¬ excess1067 p p ∧ excess1067 p (2*p) ∧ excess1067 p (4*p) ∧ excess1067 p (5*p)) := by
  refine ⟨by decide, ?_⟩
  unfold excess1067
  omega

end Talmud.AdmissionSeparatesLossFromPenalty
