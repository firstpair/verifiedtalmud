import VerifiedTalmud.Catalog
/-! 78a:1–2. The stated aim of making distress visible is to elicit prayer. The cited baraita links public notice with the community’s appeal for mercy. Exactly the same seven-word sequence follows the wider description of a person experiencing misfortune. -/
namespace Talmud.PublicNoticeAndThePrayerForMercy
open Catalog

def paragraph1 : List String := ["דניכחוש", "חיליה", "אלא", "סוקרו", "בסיקרא", "אמאי", "כי", "היכי", "דליחזיוה", "אינשי", "וליבעי", "רחמי", "עילויה"]
def paragraph2 : List String := ["כדתניא", "(ויקרא", "יג,", "מה)", "וטמא", "טמא", "יקרא", "צריך", "להודיע", "לרבים", "ורבים", "מבקשים", "עליו", "רחמים", "וכן", "מי", "שאירע", "בו", "דבר", "צריך", "להודיע", "לרבים", "ורבים", "מבקשים", "עליו", "רחמים"]

def words : List String := paragraph1 ++ paragraph2
abbrev notice128 := (paragraph2.drop 7).take 7

theorem textualCase  :
    ((words.drop 6).take 7 = ["כי", "היכי", "דליחזיוה", "אינשי", "וליבעי", "רחמי", "עילויה"] ∧
     (words.drop 17).take 3 = ["וטמא", "טמא", "יקרא"]) ∧
    (notice128.take 3 = ["צריך","להודיע","לרבים"] ∧ notice128.drop 3 = ["ורבים","מבקשים","עליו","רחמים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 5 = ["וכן", "מי", "שאירע", "בו", "דבר"] ∧
     (words.drop 32).take 7 = ["צריך", "להודיע", "לרבים", "ורבים", "מבקשים", "עליו", "רחמים"]) ∧
    (paragraph2.drop 19 = notice128 ∧ notice128.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PublicNoticeAndThePrayerForMercy
