import VerifiedTalmud.Catalog
/-! 39b:4–6. Woollen threads discharge the fringe duty in a linen garment; the flags mark woollen threads, a linen garment, and the reverse being valid too. Levi is Levi ben Sisi, Shmuel’s teacher. Since the verse joins “wool and linen together” to “make fringes”, it is all the same, wool on linen or linen on wool; if so the reverse is valid too. -/
namespace Talmud.WoolThreadsOnLinenGarment
open Catalog

def paragraph4 : List String := ["אמר", "שמואל", "משמיה", "דלוי", "חוטי", "צמר", "פוטרין", "בשל", "פשתן"]
def paragraph5 : List String := ["איבעיא", "להו", "של", "פשתן", "מהו", "שיפטרו", "בשל", "צמר", "צמר", "בשל", "פשתים", "הוא", "דפטר", "דכיון", "דתכלת", "פטרה", "לבן", "נמי", "פטר", "אבל", "פשתים", "בצמר", "לא"]
def paragraph6 : List String := ["או", "דלמא", "כיון", "דכתיב", "(דברים", "כב,", "יא)", "לא", "תלבש", "שעטנז", "צמר", "ופשתים", "יחדו", "גדילים", "תעשה", "לך", "לא", "שנא", "צמר", "בפשתים", "ולא", "שנא", "פשתים", "בצמר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev exempts (threadWool garmentLinen reverseToo : Bool) : Bool := (threadWool && garmentLinen) || (reverseToo && !threadWool && !garmentLinen)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  if p = «levi-b-sisi» then decide ((words.drop 3).take 1 = ["דלוי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 4).take 5 = ["חוטי", "צמר", "פוטרין", "בשל", "פשתן"]) ∧
    (exempts true true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 48).take 8 = ["לא", "שנא", "צמר", "בפשתים", "ולא", "שנא", "פשתים", "בצמר"]) ∧
    (exempts false false true = true ∧ exempts false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoolThreadsOnLinenGarment
