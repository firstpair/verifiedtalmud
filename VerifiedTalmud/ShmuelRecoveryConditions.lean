import VerifiedTalmud.Catalog
/-! 97a:3. For a recovered offering compare Shmuel’s analogy with Rabbi Yoḥanan’s necessary timing condition. Death means that the corresponding sin offering would be left to die. Passing the timing test alone does not establish eligibility. Compare a recovery before and a recovery after slaughter. The first alone must fail Shmuel’s positive test to prevent a conflict with the timing requirement. -/
namespace Talmud.ShmuelRecoveryConditions
open Catalog

def words : List String := ["אמר", "שמואל", "כל", "שבחטאת", "מתה", "בפסח", "קרב", "שלמים", "וכל", "שבחטאת", "רועה", "בפסח", "נמי", "רועה", "ורבי", "יוחנן", "אמר", "אין", "הפסח", "קרב", "שלמים", "אלא", "שנמצא", "אחר", "שחיטה", "אבל", "קודם", "שחיטה", "לא"]

abbrev permits (who : Person) (death afterSlaughter : Bool) := if who = «shmuel-(amora)» then death else afterSlaughter

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  false

theorem textualCase (d a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["כל", "שבחטאת", "מתה", "בפסח", "קרב", "שלמים"] ∧
     (words.drop 17).take 8 = ["אין", "הפסח", "קרב", "שלמים", "אלא", "שנמצא", "אחר", "שחיטה"]) ∧
    ((permits «shmuel-(amora)» d a = true ∧ permits «rabbi-yochanan-b-napacha» d a = false) ↔ d = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence (beforeCase afterCase : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 4 = ["אבל", "קודם", "שחיטה", "לא"]) ∧
    (((permits «shmuel-(amora)» beforeCase false = true → permits «rabbi-yochanan-b-napacha» beforeCase false = true) ∧ (permits «shmuel-(amora)» afterCase true = true → permits «rabbi-yochanan-b-napacha» afterCase true = true)) ↔ beforeCase = false) := by
  refine ⟨by decide, ?_⟩
  cases beforeCase <;> cases afterCase <;> decide

end Talmud.ShmuelRecoveryConditions
