import VerifiedTalmud.Catalog
/-! 2:7:5. One observation and two open explanations. -/
namespace Talmud.UnknownImmersionPurpose
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בְּרִבִּי", "חֲנִינָא", "רָאוּ", "אוֹתוֹ", "טוֹבֵל.", "אִם", "לְקֵרוּיוֹ", "לֹא", "יָדְעִין", "אִם", "לְהָקֵר", "גוּפוֹ", "שֶׁאֵין", "רְחִיצַת", "צוֹנֵין", "רְחִיצָה", "לֹא", "יָדְעִין."]

def observation (p : Person) (_cooling : Bool) := if p = «rabbi-yose-b-chanina» then (words.drop 4).take 3 else []
theorem uncertainty : words[9]? = words[18]? ∧ words[9]? = some "לֹא" ∧
    observation «rabbi-yose-b-chanina» true = observation «rabbi-yose-b-chanina» false ∧
    observation «rabbi-yose-b-chanina» true = ["רָאוּ","אוֹתוֹ","טוֹבֵל."] := by decide
theorem notRecovered : ¬ ∃ f : List String → Bool, ∀ c, f (observation «rabbi-yose-b-chanina» c) = c := by
  rintro ⟨f,h⟩
  have e : true = false := (h true).symm.trans ((congrArg f uncertainty.2.2.1).trans (h false))
  contradiction

end Talmud.UnknownImmersionPurpose
