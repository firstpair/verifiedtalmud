import VerifiedTalmud.Catalog
/-! 6:5:2. Paid watchmen. Interest. -/
namespace Talmud.AntichresisInterest
open Catalog

def words : List String := ["הלכה:", "כָּל", "הָאוּמָּנִין", "שׁוֹמְרֵי", "שָׂכָר", "כול׳.", "הָדָא", "אַנְטִיכְרֵיסִים", "רִבִּית", "הוּא."]

abbrev interest4552 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["כָּל", "הָאוּמָּנִין", "שׁוֹמְרֵי", "שָׂכָר"]) ∧
    (interest4552 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["הָדָא", "אַנְטִיכְרֵיסִים", "רִבִּית", "הוּא."]) ∧
    (interest4552 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AntichresisInterest
