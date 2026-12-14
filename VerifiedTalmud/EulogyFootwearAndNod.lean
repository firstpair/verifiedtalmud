import VerifiedTalmud.Catalog
/-! 27b:8–9. A true flag denotes a sandal and a false flag a shoe. Only these two are compared. The flag records that the mourner has nodded his head. -/
namespace Talmud.EulogyFootwearAndNod
open Catalog

def paragraph8 : List String := ["תנו", "רבנן", "המקלס", "לא", "יקלס", "בסנדל", "אלא", "במנעל", "מפני", "הסכנה"]
def paragraph9 : List String := ["אמר", "רבי", "יוחנן", "אבל", "כיון", "שניענע", "ראשו", "שוב", "אין", "מנחמין", "רשאין", "לישב", "אצלו"]

def words : List String := paragraph8 ++ paragraph9
abbrev safeFootwear (sandal : Bool) := !sandal
abbrev maySit (nodded : Bool) := !nodded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["לא", "יקלס", "בסנדל", "אלא", "במנעל", "מפני", "הסכנה"]) ∧
    (safeFootwear s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 9 = ["כיון", "שניענע", "ראשו", "שוב", "אין", "מנחמין", "רשאין", "לישב", "אצלו"]) ∧
    (maySit n = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.EulogyFootwearAndNod
