import VerifiedTalmud.Catalog
/-! 60b:22–23. One verse speaks of lentils and the other of barley, fitting the view that David asked to exchange barley for lentils. The first flag is the exchange explanation; the second that Jewish lentil stacks were also there. There were also stacks of lentils belonging to Jews, in which the Philistines hid. The first flag is the exchange explanation; the second that Jewish lentil stacks were there. -/
namespace Talmud.LentilsAndBarleyStacks
open Catalog

def paragraph22 : List String := ["בשלמא", "למאן", "דאמר", "לאחלופי", "היינו", "דכתיב", "חד", "קרא", "(שמואל", "ב", "כג,", "יא)", "ותהי", "שם", "חלקת", "השדה", "מלאה", "עדשים", "וכתיב", "חד", "קרא", "(דברי", "הימים", "א", "יא,", "יג)", "ותהי", "חלקת", "השדה", "מלאה", "שעורים"]
def paragraph23 : List String := ["אלא", "למאן", "דאמר", "למקלי", "מאי", "איבעיא", "להו", "להני", "תרי", "קראי", "אמר", "לך", "דהוו", "נמי", "גדישים", "דעדשים", "דישראל", "דהוו", "מיטמרו", "בהו", "פלשתים"]

def words : List String := paragraph22 ++ paragraph23
abbrev versesAgree (exchange hiddenLentils : Bool) : Bool := exchange || hiddenLentils
abbrev cropsNamed : Nat := 2

theorem textualCase (h : Bool) :
    ((words.drop 12).take 6 = ["ותהי", "שם", "חלקת", "השדה", "מלאה", "עדשים"]) ∧
    (versesAgree true h = true ∧ versesAgree false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    ((words.drop 43).take 5 = ["דהוו", "נמי", "גדישים", "דעדשים", "דישראל"]) ∧
    (versesAgree e true = true ∧ cropsNamed = 2) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LentilsAndBarleyStacks
