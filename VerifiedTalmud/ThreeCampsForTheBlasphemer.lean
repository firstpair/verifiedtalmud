import VerifiedTalmud.Catalog
/-! 43a:5–6. Moses sat in the Levite camp: “take out” moves the blasphemer out of the Levite camp, “outside the camp” out of the Israelite camp, and “they took out” records the execution, so three roles. It covers the remaining instructions, one for laying hands on him and one for pushing him; with the exits it would count three. -/
namespace Talmud.ThreeCampsForTheBlasphemer
open Catalog

def paragraph5 : List String := ["רב", "אשי", "אמר", "משה", "היכא", "הוה", "יתיב", "במחנה", "לוייה", "ואמר", "ליה", "רחמנא", "הוצא", "את", "המקלל", "חוץ", "למחנה", "לוייה", "אל", "מחוץ", "למחנה", "חוץ", "למחנה", "ישראל", "ויוציאו", "את", "המקלל", "לעשייה"]
def paragraph6 : List String := ["עשייה", "בהדיא", "כתיב", "בהו", "ובני", "ישראל", "עשו", "כאשר", "צוה", "ה'", "את", "משה", "ההוא", "מיבעי", "ליה", "חד", "לסמיכה", "וחד", "לדחייה"]

def words : List String := paragraph5 ++ paragraph6
abbrev roles (first second third : Bool) : Nat := (if first then 1 else 0) + (if second then 1 else 0) + (if third then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «moses» then decide ((words.drop 3).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «moses» = true ∧
     (words.drop 3).take 6 = ["משה", "היכא", "הוה", "יתיב", "במחנה", "לוייה"]) ∧
    (roles true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «moses» = true ∧
     (words.drop 43).take 4 = ["חד", "לסמיכה", "וחד", "לדחייה"]) ∧
    (roles false true true = 2 ∧ roles e true true = (if e then 3 else 2)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThreeCampsForTheBlasphemer
