import VerifiedTalmud.Catalog
/-! 64a:5–7. For the material discussed, spinning alone does not satisfy the combined condition. The verbal analogy makes the same two textile properties necessary in both cases. This equivalence concerns only the cited textile test. -/
namespace Talmud.SpunAndWovenInBothTexts
open Catalog

def paragraph5 : List String := ["יכול", "שאני", "מרבה", "את", "החבלים", "ואת", "המשיחות", "ודין", "הוא", "טימא", "בשרץ", "וטימא", "במת", "מה", "כשטימא", "בשרץ", "לא", "טימא", "אלא", "טווי", "ואריג", "אף", "כשטימא", "במת", "לא", "טימא", "אלא", "טווי", "ואריג"]
def paragraph6 : List String := ["הן", "אם", "היקל", "בטמא", "שרץ", "שהיא", "קלה", "נקיל", "בטומאת", "המת", "שהיא", "חמורה", "תלמוד", "לומר", "בגד", "ועור", "בגד", "ועור", "לגזירה", "שוה"]
def paragraph7 : List String := ["נאמר", "(ויקרא", "יא,", "לב)", "בגד", "ועור", "בשרץ", "ונאמר", "(במדבר", "לא,", "כ)", "בגד", "ועור", "במת", "מה", "בגד", "ועור", "האמור", "בשרץ", "לא", "טימא", "אלא", "טווי", "ואריג", "אף", "בגד", "ועור", "האמור", "במת", "לא", "טימא", "אלא", "טווי", "ואריג"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev covered (corpse spun woven : Bool) := if corpse then woven && spun else spun && woven

theorem textualCase (c : Bool) :
    ((words.drop 0).take 7 = ["יכול", "שאני", "מרבה", "את", "החבלים", "ואת", "המשיחות"] ∧
     (words.drop 16).take 5 = ["לא", "טימא", "אלא", "טווי", "ואריג"]) ∧
    (covered c true false = false ∧ covered c true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s w : Bool) :
    ((words.drop 53).take 3 = ["בגד", "ועור", "בשרץ"] ∧
     (words.drop 60).take 3 = ["בגד", "ועור", "במת"] ∧
     (words.drop 73).take 10 = ["אף", "בגד", "ועור", "האמור", "במת", "לא", "טימא", "אלא", "טווי", "ואריג"]) ∧
    (covered true s w = covered false s w ∧ (covered true s w = true ↔ s = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.SpunAndWovenInBothTexts
