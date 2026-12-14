import VerifiedTalmud.Catalog
/-! 66b:13. The number ranks the impurities by the camps they are sent from: corpse impurity 1, a zav 2, a leper 3. Naming the least severe would have sufficed. The flag says those impure by a corpse are sent out. All the more so zavim and lepers, whose impurity is more severe; the verse names them to teach that corpse impurity itself is set aside for the Paschal lamb. -/
namespace Talmud.SendingOutTheImpureAFortiori
open Catalog

def words : List String := ["אלא", "אמר", "רבי", "שמעון", "בן", "לקיש", "מהכא", "(במדבר", "ה,", "ב)", "וישלחו", "מן", "המחנה", "כל", "צרוע", "וכל", "זב", "וכל", "טמא", "לנפש", "יאמר", "טמאי", "מתים", "ואל", "יאמר", "זבין", "ומצורעין", "ואני", "אומר", "אם", "טמאי", "מתים", "משתלחין", "זבין", "ומצורעין", "לא", "כל", "שכן"]

abbrev rank (impurity : String) : Nat := if impurity = "corpse" then 1 else if impurity = "zav" then 2 else if impurity = "leper" then 3 else 0
abbrev moreSevere (a b : String) : Bool := decide (rank a < rank b)
abbrev sentOut (impurity : String) (corpseSent : Bool) : Bool := corpseSent && decide (rank impurity ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 5 = ["אמר", "רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 7 = ["יאמר", "טמאי", "מתים", "ואל", "יאמר", "זבין", "ומצורעין"]) ∧
    (moreSevere "corpse" "zav" = true ∧ moreSevere "zav" "leper" = true ∧ moreSevere "leper" "corpse" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 33).take 5 = ["זבין", "ומצורעין", "לא", "כל", "שכן"]) ∧
    (sentOut "zav" true = true ∧ sentOut "leper" true = true ∧ sentOut "pure" true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SendingOutTheImpureAFortiori
