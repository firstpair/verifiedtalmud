import VerifiedTalmud.Catalog
/-! 56b:15–16. Dwells amid impurity. Presence with them. -/
namespace Talmud.DwellsAmidImpurity
open Catalog

def paragraph15 : List String := ["מה", "לפני", "לפנים", "אחת", "למעלה", "ושבע", "למטה", "מדם", "הפר", "כך", "מזה", "בהיכל", "וכשם", "שלפני", "לפנים", "אחת", "למעלה", "ושבע", "למטה", "מדם", "השעיר", "כך", "מזה", "בהיכל", "(ויקרא", "טז,", "טז)", "השוכן", "אתם", "בתוך", "טומאתם", "אפילו", "בשעת", "שהן", "טמאים", "שכינה", "עמהם"]
def paragraph16 : List String := ["אמר", "ליה", "ההוא", "צדוקי", "לר'", "חנינא"]

def words : List String := paragraph15 ++ paragraph16
abbrev present4912 : Bool := true

theorem textualCase  :
    ((words.drop 27).take 4 = ["השוכן", "אתם", "בתוך", "טומאתם"]) ∧
    (present4912 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 6 = ["אפילו", "בשעת", "שהן", "טמאים", "שכינה", "עמהם"]) ∧
    (present4912 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DwellsAmidImpurity
