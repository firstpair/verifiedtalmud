import VerifiedTalmud.Catalog
/-! 9:2:26. The flag says whether he inherited. Praise to Him Who is good. -/
namespace Talmud.TrueJudgeAndGoodInheritance
open Catalog

def words : List String := ["אָמְרוּ", "לוֹ", "מֵת", "אָבִיו.", "אוֹמֵר", "בָּרוּךְ", "דַּיָין", "הָאֱמֶת.", "מֵת", "וְהוֹרִישׁוֹ", "אוֹמֵר", "בָּרוּךְ", "הַטּוֹב", "וְהַמֵּטִיב."]

abbrev blessing2592 (inherits : Bool) : String := if inherits then "good" else "true judge"

theorem textualCase  :
    ((words.drop 2).take 6 = ["מֵת", "אָבִיו.", "אוֹמֵר", "בָּרוּךְ", "דַּיָין", "הָאֱמֶת."]) ∧
    (blessing2592 false = "true judge") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["מֵת", "וְהוֹרִישׁוֹ", "אוֹמֵר", "בָּרוּךְ", "הַטּוֹב", "וְהַמֵּטִיב."]) ∧
    (blessing2592 true = "good") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrueJudgeAndGoodInheritance
