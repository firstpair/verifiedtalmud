import VerifiedTalmud.Catalog
/-! 47b:5–6. The first flag marks objects that have an owner, the second a Jewish owner. Rav Yehuda says in Shmuel’s name that a gentile’s objects do not acquire residence. The first flag marks objects that have an owner, the second a Jewish owner. For the Rabbis even ownerless objects do not acquire residence, so it is obvious that a gentile’s objects do not. -/
namespace Talmud.GentilesObjectsAndResidence
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "חפצי", "נכרי", "אין", "קונין", "שביתה"]
def paragraph6 : List String := ["למאן", "אילימא", "לרבנן", "פשיטא", "השתא", "חפצי", "הפקר", "דלית", "להו", "בעלים", "אין", "קונין", "שביתה", "חפצי", "הנכרי", "דאית", "להו", "בעלים", "מיבעיא"]

def words : List String := paragraph5 ++ paragraph6
abbrev acquiresResidence (hasOwner jewishOwner : Bool) : Bool := hasOwner && jewishOwner

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 3 = ["אמר", "שמואל", "חפצי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["חפצי", "נכרי", "אין", "קונין", "שביתה"]) ∧
    (acquiresResidence true false = false ∧ acquiresResidence true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (j : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 9 = ["השתא", "חפצי", "הפקר", "דלית", "להו", "בעלים", "אין", "קונין", "שביתה"]) ∧
    (acquiresResidence false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.GentilesObjectsAndResidence
