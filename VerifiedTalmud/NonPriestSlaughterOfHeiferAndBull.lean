import VerifiedTalmud.Catalog
/-! 42a:10–11. The first flag marks the red heifer (otherwise the High Priest’s bull), the second Shmuel’s view (otherwise Rav’s). For Shmuel “before him” means a non-priest slaughters while Elazar watches, so the heifer is valid, while the bull, written with “Aaron”, is not. The first flag marks the red heifer, the second Shmuel’s view. Rav reads “before him” as forbidding the priest to divert his attention; for him the heifer needs a priest and the bull does not. -/
namespace Talmud.NonPriestSlaughterOfHeiferAndBull
open Catalog

def paragraph10 : List String := ["ולשמואל", "דאמר", "פרו", "פסולה", "מאי", "שנא", "פרו", "דכתיב", "אהרן", "וחוקה", "פרה", "נמי", "הא", "כתיב", "אלעזר", "וחוקה", "שאני", "התם", "דכתיב", "(במדבר", "יט,", "ג)", "ושחט", "אותה", "לפניו", "שיהא", "זר", "שוחט", "ואלעזר", "רואה"]
def paragraph11 : List String := ["ורב", "שלא", "יסיח", "דעתו", "ממנה", "ושמואל", "שלא", "יסיח", "דעתו", "מנא", "ליה", "נפקא", "ליה", "(במדבר", "יט,", "ה)", "מושרף", "את", "הפרה", "לעיניו"]

def words : List String := paragraph10 ++ paragraph11
abbrev nonPriestValid (heifer shmuel : Bool) : Bool := heifer == shmuel

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["ולשמואל", "דאמר"]) else
  if p = «rav» then decide ((words.drop 30).take 2 = ["ורב", "שלא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["שיהא", "זר", "שוחט", "ואלעזר", "רואה"]) ∧
    (nonPriestValid true true = true ∧ nonPriestValid false true = false ∧ nonPriestValid x (!x) = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 5 = ["ורב", "שלא", "יסיח", "דעתו", "ממנה"]) ∧
    (nonPriestValid true false = false ∧ nonPriestValid false false = true ∧ nonPriestValid h h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NonPriestSlaughterOfHeiferAndBull
