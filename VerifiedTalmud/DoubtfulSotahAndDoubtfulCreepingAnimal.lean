import VerifiedTalmud.Catalog
/-! 28a:21–22. The flags mark certain and doubtful defilement. A doubtful case is forbidden like a certain one. The flags mark that doubt counts for sotah and that the creeping animal is the stricter case (unwitting like intentional). By the a fortiori argument, doubt counts for the creeping animal too. -/
namespace Talmud.DoubtfulSotahAndDoubtfulCreepingAnimal
open Catalog

def paragraph21 : List String := ["מה", "ת\"ל", "והיא", "נטמאה", "והיא", "לא", "נטמאה", "אם", "נטמאה", "למה", "שותה", "אם", "לא", "נטמאה", "למה", "משקה", "מגיד", "לך", "הכתוב", "שהספק", "אסורה"]
def paragraph22 : List String := ["מכאן", "אתה", "דן", "לשרץ", "ומה", "סוטה", "שלא", "עשה", "בה", "שוגג", "כמזיד", "ואונס", "כרצון", "עשה", "בה", "ספק", "כודאי", "שרץ", "שעשה", "בו", "שוגג", "כמזיד", "ואונס", "כרצון", "אינו", "דין", "שיעשה", "בו", "ספק"]

def words : List String := paragraph21 ++ paragraph22
abbrev forbiddenSotah (certain doubtful : Bool) : Bool := certain || doubtful
abbrev sheretzDoubtImpure (sotahDoubtCounts sheretzStricter : Bool) : Bool := sotahDoubtCounts && sheretzStricter

theorem textualCase (d : Bool) :
    ((words.drop 16).take 5 = ["מגיד", "לך", "הכתוב", "שהספק", "אסורה"]) ∧
    (forbiddenSotah false true = true ∧ forbiddenSotah false false = false ∧ forbiddenSotah true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 38).take 7 = ["שרץ", "שעשה", "בו", "שוגג", "כמזיד", "ואונס", "כרצון"]) ∧
    (sheretzDoubtImpure true true = true ∧ sheretzDoubtImpure false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubtfulSotahAndDoubtfulCreepingAnimal
