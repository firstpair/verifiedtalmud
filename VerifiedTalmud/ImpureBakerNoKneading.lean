import VerifiedTalmud.Catalog
/-! 4:10:1. The flag says whether the help is kneading. Allowed. -/
namespace Talmud.ImpureBakerNoKneading
open Catalog

def words : List String := ["משנה:", "נַחְתּוֹם", "שֶׁהוּא", "עוֹשֶׂה", "בְטוּמְאָה", "לֹא", "לָשִׁין", "וְלֹא", "עוֹרְכִין", "עִמּוֹ", "אֲבָל", "מוֹלִיכִין", "עִמּוֹ", "פַת", "לַפַּלְטָר."]

abbrev mayHelp3129 (kneading : Bool) : Bool := !kneading

theorem textualCase  :
    ((words.drop 1).take 9 = ["נַחְתּוֹם", "שֶׁהוּא", "עוֹשֶׂה", "בְטוּמְאָה", "לֹא", "לָשִׁין", "וְלֹא", "עוֹרְכִין", "עִמּוֹ"]) ∧
    (mayHelp3129 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["אֲבָל", "מוֹלִיכִין", "עִמּוֹ", "פַת", "לַפַּלְטָר."]) ∧
    (mayHelp3129 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureBakerNoKneading
