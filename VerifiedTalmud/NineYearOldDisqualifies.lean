import VerifiedTalmud.Catalog
/-! 96a:12–13. On the emended reading, his levirate betrothal counts only when it came first. Relations disqualify at any point. He disqualifies by relations alone. They disqualify by relations, betrothal, a bill of divorce and halitza. -/
namespace Talmud.NineYearOldDisqualifies
open Catalog

def paragraph12 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "בן", "תשע", "שנים", "ויום", "אחד", "הוא", "פוסל", "תחלה", "והן", "פוסלין", "תחלה", "וסוף", "בד\"א", "במאמר", "אבל", "ביאה", "פוסלת", "אפי'", "בסוף", "כיצד", "בן", "ט'", "שנים", "ויום", "אחד", "הבא", "על", "יבמתו", "פסל", "ע\"י", "אחין"]
def paragraph13 : List String := ["ומי", "אית", "ליה", "מאמר", "כלל", "ע\"י", "אחין", "והתניא", "בן", "ט'", "שנים", "ויום", "אחד", "הוא", "פוסל", "בדבר", "אחד", "והאחין", "פוסלין", "על", "ידו", "בארבעה", "דברים", "הוא", "פוסל", "ע\"י", "אחין", "בביאה", "והאחין", "פוסלין", "על", "ידו", "בביאה", "במאמר", "בגט", "בחליצה"]

def words : List String := paragraph12 ++ paragraph13
abbrev disqualifies (byRelations actedLast : Bool) := byRelations || !actedLast

theorem textualCase (r : Bool) :
    ((words.drop 18).take 3 = ["אבל", "ביאה", "פוסלת"]) ∧
    (disqualifies r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h b : Nat) :
    ((words.drop 48).take 10 = ["הוא", "פוסל", "בדבר", "אחד", "והאחין", "פוסלין", "על", "ידו", "בארבעה", "דברים"]) ∧
    (h = 1 → b = 4 → b - h = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NineYearOldDisqualifies
