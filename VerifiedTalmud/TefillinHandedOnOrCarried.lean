import VerifiedTalmud.Catalog
/-! 97b:1–2. Methods are 0 covering them in place, 1 handing them from one person to the next, 2 carrying them less than four cubits at a time. The first flag marks Rabbi Shimon’s view, the second danger from robbers. Where the danger is from gentiles, Rabbi Shimon has them passed hand to hand. The mishna is read as incomplete: under danger from robbers one carries them less than four cubits at a time, on either view. -/
namespace Talmud.TefillinHandedOnOrCarried
open Catalog

def paragraph1 : List String := ["א\"ל", "אביי", "במאי", "אוקימתא", "למתניתין", "בסכנת", "עו\"ג", "אימא", "סיפא", "ר'", "שמעון", "אומר", "נותנן", "לחבירו", "וחבירו", "לחבירו", "כל", "שכן", "דאוושא", "מילתא"]
def paragraph2 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "במה", "דברים", "אמורים", "בסכנת", "עו\"ג", "אבל", "בסכנת", "ליסטים", "מוליכן", "פחות", "פחות", "מד'", "אמות:"]

def words : List String := paragraph1 ++ paragraph2
abbrev rescue (shimonView robberDanger : Bool) : Nat := if robberDanger then 2 else if shimonView then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 4 = ["נותנן", "לחבירו", "וחבירו", "לחבירו"]) ∧
    (rescue true false = 1 ∧ rescue false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 7 = ["אבל", "בסכנת", "ליסטים", "מוליכן", "פחות", "פחות", "מד'"]) ∧
    (rescue s true = 2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TefillinHandedOnOrCarried
