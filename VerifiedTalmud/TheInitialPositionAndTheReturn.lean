import VerifiedTalmud.Catalog
/-! 38a:3–4. In this textual comparison the first flag records prior extension and the second subsequent bending. Hold the other criteria fixed. Rav Anan reports Shmuel at 38a:2. In the added case the limb began straight, so no prior extension occurred during observation. -/
namespace Talmud.TheInitialPositionAndTheReturn
open Catalog

def paragraph3 : List String := ["מאי", "קמ\"ל", "תנינא", "בהמה", "דקה", "שפשטה", "ידה", "ולא", "החזירה", "פסולה", "שאינה", "אלא", "הוצאת", "נפש", "הא", "החזירה", "כשרה"]
def paragraph4 : List String := ["אי", "ממתני'", "הוה", "אמינא", "דוקא", "דכייפה", "ופשטה", "והדר", "כייפה", "לה", "אבל", "פשוטה", "וכפפתה", "לא", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4
def context38ap2 : List String := ["מאי", "נינהו", "דברים", "שהמיתה", "עושה", "אמר", "רב", "ענן", "לדידי", "מפרשא", "לי", "מיניה", "דמר", "שמואל", "היתה", "ידה", "כפופה", "ופשטתה", "דבר", "שהמיתה", "עושה", "פשוטה", "וכפפה", "דברים", "שאין", "המיתה", "עושה"]
abbrev evidence1997 (extended bent broad : Bool) := bent && (extended || broad)
def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((context38ap2.drop 6).take 2 = ["רב", "ענן"]) else
  if p = «shmuel-(amora)» then decide ((context38ap2.drop 13).take 1 = ["שמואל"]) else
  false

theorem textualCase (e b : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 7 = ["בהמה", "דקה", "שפשטה", "ידה", "ולא", "החזירה", "פסולה"] ∧
     (words.drop 14).take 3 = ["הא", "החזירה", "כשרה"]) ∧
    (evidence1997 e b false = true ↔ e = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

theorem consequence (e b : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 5 = ["אבל", "פשוטה", "וכפפתה", "לא", "קמ\"ל"]) ∧
    (evidence1997 e b true ≠ evidence1997 e b false ↔ e = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

end Talmud.TheInitialPositionAndTheReturn
