import VerifiedTalmud.Catalog
/-! 7:7:3. Forbidden. Get older than son. -/
namespace Talmud.NotAloneWithHer
open Catalog

def words : List String := ["וְאָסוּר", "לְהִתְיַיחֵד", "עִמָּ[הּ]", "מִכְּבָר", "שֶׁמָּא", "יַעֲבוֹר", "מִכְּנֶגֶד", "פָּנֶיהָ", "ל", "יוֹם", "וְנִמְצָא", "גִיטָּהּ", "גָּדוֹל", "מִבְּנָהּ."]

abbrev alone5454 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["וְאָסוּר", "לְהִתְיַיחֵד", "עִמָּ[הּ]", "מִכְּבָר"]) ∧
    (alone5454 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["וְנִמְצָא", "גִיטָּהּ", "גָּדוֹל", "מִבְּנָהּ."]) ∧
    (alone5454 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAloneWithHer
