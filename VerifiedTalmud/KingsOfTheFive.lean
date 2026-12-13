import VerifiedTalmud.Catalog
/-! 48b:14–19. NARRATIVE Record the five correspondences in Rav’s account without claiming that the events occurred because of the curse. Jeconiah is indexed as Jehoiachin. -/
namespace Talmud.KingsOfTheFive
open Catalog

def frameText : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "כל", "קללות", "שקילל", "דוד", "את", "יואב", "נתקיימו", "בזרעו", "של", "דוד", "(שמואל", "ב", "ג,", "כט)", "אל", "יכרת", "מבית", "יואב", "זב", "ומצורע", "ומחזיק", "בפלך", "ונופל", "בחרב", "וחסר", "לחם"]

inductive Clause where | discharge | affliction | staff | fall | bread deriving DecidableEq
def king : Clause → Person
  | .discharge => «rehoboam»
  | .affliction => «uzziah»
  | .staff => «asa»
  | .fall => «josiah»
  | .bread => «jehoiachin»

theorem recover (x y : Clause) (h : king x = king y) : x = y := by
  cases x <;> cases y <;> revert h <;> decide

theorem distinct : ([king .discharge,king .affliction,king .staff,king .fall,king .bread] :
    List Person) = [«rehoboam»,«uzziah»,«asa»,«josiah»,«jehoiachin»] ∧ ([«rehoboam»,«uzziah»,«asa»,«josiah»,«jehoiachin»] : List Person).Nodup := by
  decide

theorem excluded (x : Clause) : king x ≠ «yoav» ∧ king x ≠ «king-david» := by
  cases x <;> decide

theorem frame : frameText[8]? = frameText[14]? ∧ frameText[10]? = frameText[22]? ∧
    frameText[8]? ≠ frameText[10]? := by decide

end Talmud.KingsOfTheFive
