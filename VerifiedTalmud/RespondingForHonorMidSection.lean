import VerifiedTalmud.Catalog
/-! 13b:27–28. Greet out of respect and return a greeting to anyone. Flags: between sections; for honor. In the middle one greets out of fear and responds out of respect, so a response there depends on honor. The abbreviation ר״י is not linked to a catalog entry. -/
namespace Talmud.RespondingForHonorMidSection
open Catalog

def paragraph27 : List String := ["משיב", "מחמת", "מאי", "אילימא", "מפני", "הכבוד", "השתא", "משאל", "שאיל", "אהדורי", "מבעיא", "אלא", "שואל", "מפני", "הכבוד", "ומשיב", "שלום", "לכל", "אדם", "אימא", "סיפא", "ובאמצע", "שואל", "מפני", "היראה", "ומשיב"]
def paragraph28 : List String := ["משיב", "מחמת", "מאי", "אילימא", "מפני", "היראה", "השתא", "משאל", "שאיל", "אהדורי", "מבעיא", "אלא", "מפני", "הכבוד", "היינו", "דר\"י", "דתנן", "ר\"י", "אומר", "באמצע", "שואל", "מפני", "היראה", "ומשיב", "מפני", "הכבוד", "ובפרקים", "שואל", "מפני", "הכבוד", "ומשיב", "שלום", "לכל", "אדם"]

def words : List String := paragraph27 ++ paragraph28
abbrev mayRespond (betweenSections forHonor : Bool) := betweenSections || forHonor

theorem textualCase (h : Bool) :
    ((words.drop 11).take 8 = ["אלא", "שואל", "מפני", "הכבוד", "ומשיב", "שלום", "לכל", "אדם"]) ∧
    (mayRespond true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 45).take 7 = ["באמצע", "שואל", "מפני", "היראה", "ומשיב", "מפני", "הכבוד"]) ∧
    (mayRespond false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RespondingForHonorMidSection
