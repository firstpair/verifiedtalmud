import VerifiedTalmud.Catalog
/-! 85b:4–5. The flag says whether he cursed rather than struck. Count the kinds of parents protected: striking covers a sinful parent too, cursing does not. The a fortiori inference would exempt the curser, so the verse is needed. -/
namespace Talmud.CursingAfterDeath
open Catalog

def paragraph4 : List String := ["גמ'", "ת\"ר", "(ויקרא", "כ,", "ט)", "אביו", "ואמו", "קלל", "לאחר", "מיתה", "שיכול", "הואיל", "וחייב", "במכה", "וחייב", "במקלל", "מה", "מכה", "אינו", "חייב", "אלא", "מחיים", "אף", "המקלל", "אינו", "חייב", "אלא", "מחיים"]
def paragraph5 : List String := ["ועוד", "ק\"ו", "ומה", "מכה", "שעשה", "בו", "שלא", "בעמך", "כבעמך", "לא", "חייב", "בו", "לאחר", "מיתה", "מקלל", "שלא", "עשה", "בו", "שלא", "בעמך", "כבעמך", "אינו", "דין", "שלא", "חייב", "בו", "לאחר", "מיתה"]

def words : List String := paragraph4 ++ paragraph5
abbrev afterDeath2217 (curses : Bool) := curses
abbrev covers2217 (curses : Bool) : Nat := if curses then 1 else 2

theorem textualCase  :
    ((words.drop 5).take 5 = ["אביו", "ואמו", "קלל", "לאחר", "מיתה"]) ∧
    (afterDeath2217 true = true ∧ afterDeath2217 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 14 = ["מקלל", "שלא", "עשה", "בו", "שלא", "בעמך", "כבעמך", "אינו", "דין", "שלא", "חייב", "בו", "לאחר", "מיתה"]) ∧
    (covers2217 true < covers2217 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CursingAfterDeath
