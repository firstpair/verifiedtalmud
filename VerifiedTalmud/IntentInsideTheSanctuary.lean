import VerifiedTalmud.Catalog
/-! 82a:21–22. The first flag marks the a fortiori argument from blood taken inside, the second a verse that excludes it. Blood brought inside disqualifies the blood outside, so intent to present it inside should disqualify too, unless a verse says otherwise. The verse “on the third day” limits disqualifying intent to the time of eating, so the argument is set aside. -/
namespace Talmud.IntentInsideTheSanctuary
open Catalog

def paragraph21 : List String := ["ותהא", "מחשבה", "בפנים", "פוסלת", "מקל", "וחומר", "ומה", "במקום", "שלא", "פסל", "דם", "שבחוץ", "את", "שבפנים", "מחשבה", "פוסלת", "בחוץ", "מקום", "שפסל", "דם", "שבפנים", "את", "דם", "שבחוץ", "אינו", "דין", "שתהא", "מחשבה", "פוסלת", "בפנים"]
def paragraph22 : List String := ["הרי", "הוא", "אומר", "(ויקרא", "ז,", "יז)", "ביום", "השלישי"]

def words : List String := paragraph21 ++ paragraph22
abbrev intentDisqualifies (aFortiori verseExcludes : Bool) : Bool := aFortiori && !verseExcludes

theorem textualCase  :
    ((words.drop 24).take 6 = ["אינו", "דין", "שתהא", "מחשבה", "פוסלת", "בפנים"]) ∧
    (intentDisqualifies true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 2 = ["ביום", "השלישי"]) ∧
    (intentDisqualifies true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntentInsideTheSanctuary
