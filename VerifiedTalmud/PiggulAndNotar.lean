import VerifiedTalmud.Catalog
/-! 2:9:2. Included. Included. -/
namespace Talmud.PiggulAndNotar
open Catalog

def words : List String := ["הלכה:", "תַּנֵּי", "שֶׁל", "פִּיגּוּל", "וְשֶׁל", "נוֹתָר", "וְשֵׁל", "קֳדָשִׁים", "קַלִּים."]

abbrev included4558 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["הלכה:", "תַּנֵּי", "שֶׁל", "פִּיגּוּל"]) ∧
    (included4558 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["וְשֶׁל", "נוֹתָר", "וְשֵׁל", "קֳדָשִׁים", "קַלִּים."]) ∧
    (included4558 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulAndNotar
