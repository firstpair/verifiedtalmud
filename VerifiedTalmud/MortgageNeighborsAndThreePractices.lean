import VerifiedTalmud.Catalog
/-! 68a:4–6. Model neighbor priority for a bordering field. Hold other qualifications fixed and compare with an ownership-only test. The clarification names the first of the three practices Rava rejects. Credit here denotes only the specified transaction. -/
namespace Talmud.MortgageNeighborsAndThreePractices
open Catalog

def paragraph4 : List String := ["ואמר", "רב", "אשי", "אמרו", "לי", "סבי", "דמתא", "מחסיא", "מאי", "משכנתא", "דשכונה", "גביה", "למאי", "נפקא", "מינה", "לדינא", "דבר", "מצרא"]
def paragraph5 : List String := ["אמר", "רבא", "לית", "הלכתא", "לא", "כטרשי", "פפונאי", "ולא", "כשטרי", "מחוזנאי", "ולא", "כחכירי", "נרשאי"]
def paragraph6 : List String := ["כטרשי", "פפונאי", "כטרשי", "דרב", "פפא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev priority (adjacent owner mortgage : Bool) := adjacent && (owner || mortgage)
inductive Practice where | credit | note | lease deriving DecidableEq
open Practice
abbrev rejected := [credit,note,lease]

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 34).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (a o : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["ואמר", "רב", "אשי"] ∧
     (words.drop 10).take 2 = ["דשכונה", "גביה"] ∧
     (words.drop 15).take 3 = ["לדינא", "דבר", "מצרא"]) ∧
    (priority a o true ≠ priority a o false ↔ a = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 18).take 13 = ["אמר", "רבא", "לית", "הלכתא", "לא", "כטרשי", "פפונאי", "ולא", "כשטרי", "מחוזנאי", "ולא", "כחכירי", "נרשאי"] ∧
     (words.drop 31).take 5 = ["כטרשי", "פפונאי", "כטרשי", "דרב", "פפא"]) ∧
    (rejected.Nodup ∧ rejected.length = 3 ∧ rejected.head? = some credit) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MortgageNeighborsAndThreePractices
