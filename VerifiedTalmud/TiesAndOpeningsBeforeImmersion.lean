import VerifiedTalmud.Catalog
/-! 3:1:8. Keep the order of the actions explicit in the quoted explanation. For sancta the two preparatory actions precede tying. For heave the description begins with tying. The passage attributes vigilance to eaters of heave. In this two-case comparison only the group not credited with vigilance has the explicit wiping step. -/
namespace Talmud.TiesAndOpeningsBeforeImmersion
open Catalog

def words : List String := ["שֶׁלֹּא", "כְּמִידַּת", "הַקּוֹדֶשׁ", "מִידַּת", "הַתְּרוּמָה.", "שֶׁבַּקּוֹדֶשׁ", "מַתִּיר", "אֶת", "הָחוּטִים", "וּמְנַגֵּב", "אֶת", "הַנְּקָבִים", "וְאַחַר", "כָּךְ", "קוֹשֵׁר", "וּבַתְּרוּמָה", "קוֹשֵׁר.", "וְאַחַר", "כָּךְ", "מַטְבִּיל.", "אוֹכְלִי", "תַרוּמָה", "זְרִיזִין", "הֵן.", "וְהֵן", "חָצִין", "אוֹתָהּ.", "אוֹכְלֵי", "הַקּוֹדֶשׁ", "אֵינָן", "זְרִיזִין", "וְאֵינָן", "חָצִים", "אוֹתָהּ."]

inductive Step1030 where
  | untie | wipe | tie | immerse
  deriving DecidableEq
open Step1030
def preparation1030 (sancta : Bool) := if sancta then [untie, wipe, tie] else [tie, immerse]

theorem textualCase (s : Bool) :
    ((words.drop 5).take 10 = ["שֶׁבַּקּוֹדֶשׁ", "מַתִּיר", "אֶת", "הָחוּטִים", "וּמְנַגֵּב", "אֶת", "הַנְּקָבִים", "וְאַחַר", "כָּךְ", "קוֹשֵׁר"] ∧
     (words.drop 15).take 5 = ["וּבַתְּרוּמָה", "קוֹשֵׁר.", "וְאַחַר", "כָּךְ", "מַטְבִּיל."]) ∧
    (((preparation1030 s).take 2 = [untie, wipe] ↔ s = true) ∧ ((preparation1030 s).head? = some tie ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 20).take 4 = ["אוֹכְלִי", "תַרוּמָה", "זְרִיזִין", "הֵן."] ∧
     (words.drop 27).take 7 = ["אוֹכְלֵי", "הַקּוֹדֶשׁ", "אֵינָן", "זְרִיזִין", "וְאֵינָן", "חָצִים", "אוֹתָהּ."]) ∧
    (wipe ∈ preparation1030 s ↔ (!s) = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TiesAndOpeningsBeforeImmersion
