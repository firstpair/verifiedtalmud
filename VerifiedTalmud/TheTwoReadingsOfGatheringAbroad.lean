import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38b:12. Compare purchase without seeing the picking to allowing another to gather in one’s sight. The two descriptions for uncertain orla and mixed plantings abroad differ only in a restricted situation. Shmuel instructs Rav Anan to use a common reading. Mar son of Ravana teaches the lenient version for both with the express condition against picking personally. -/
namespace Talmud.TheTwoReadingsOfGatheringAbroad
open Catalog

def words : List String := ["אלא", "לדידך"]

def context38bp8 : List String := ["א\"ל", "עולא", "לרב", "יהודה", "בשלמא", "לדידי", "דאמינא", "הלכה", "למשה", "מסיני", "היינו", "דשני", "לן", "בין", "ספק", "ערלה", "לספק", "כלאים"]
def context39ap1 : List String := ["ניתני", "או", "זה", "וזה", "יורד", "ולוקח", "או", "זה", "וזה", "יורד", "ולוקט", "האמר", "ליה", "שמואל", "לרב", "ענן", "תני", "או", "זה", "וזה", "יורד", "ולוקח", "או", "זה", "וזה", "יורד", "ולוקט", "מר", "בריה", "דרבנא", "מתני", "ליה", "לקולא", "זה", "וזה", "יורד", "ולוקט", "ובלבד", "שלא", "ילקוט", "ביד"]
def context38bp9 : List String := ["דתנן", "ספק", "ערלה", "בארץ", "אסור", "בסוריא", "מותר", "בחוצה", "לארץ", "יורד", "ולוקח", "ובלבד", "שלא", "יראנו", "לוקט"]
def context38bp11 : List String := ["בחוצה", "לארץ", "יורד", "ולוקט", "ובלבד", "שלא", "ילקוט", "ביד"]
def allowed (lenient sees ownHand : Bool) := !ownHand && (lenient || !sees)
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context38bp8.drop 1).take 1 = ["עולא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context38bp8.drop 2).take 2 = ["לרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context39ap1.drop 13).take 1 = ["שמואל"]) else
  if p = «rav-anan» then decide ((context39ap1.drop 14).take 2 = ["לרב", "ענן"]) else
  if p = «mar-b-rabbana» then decide ((context39ap1.drop 27).take 3 = ["מר", "בריה", "דרבנא"]) else
  false

theorem textualCase (sees own : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 2 = ["אלא", "לדידך"]) ∧
    (((context38bp9.drop 9).take 6 = ["יורד", "ולוקח", "ובלבד", "שלא", "יראנו", "לוקט"] ∧ (context38bp11.drop 2).take 6 = ["יורד", "ולוקט", "ובלבד", "שלא", "ילקוט", "ביד"] ∧ (context39ap1.drop 1).take 10 = ["או", "זה", "וזה", "יורד", "ולוקח", "או", "זה", "וזה", "יורד", "ולוקט"]) ∧ (allowed true sees own ≠ allowed false sees own ↔ sees = true ∧ own = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sees <;> cases own <;> decide

theorem consequence (sees own : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-anan» = true ∧
     inPassage «mar-b-rabbana» = true ∧
     (words.drop 0).take 2 = ["אלא", "לדידך"]) ∧
    (((context39ap1.drop 1).take 10 = ["או", "זה", "וזה", "יורד", "ולוקח", "או", "זה", "וזה", "יורד", "ולוקט"] ∧ (context39ap1.drop 30).take 11 = ["מתני", "ליה", "לקולא", "זה", "וזה", "יורד", "ולוקט", "ובלבד", "שלא", "ילקוט", "ביד"]) ∧ (allowed true sees own = allowed true (!sees) own ∧ (allowed true sees own = false ↔ own = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sees <;> cases own <;> decide

end Talmud.TheTwoReadingsOfGatheringAbroad
