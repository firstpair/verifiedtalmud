import VerifiedTalmud.Catalog
/-! 13b:8–9. The flags mark that the damaging ox is identified and that two owners each say “your ox did it”. Rav Yehuda: the clause excludes the case where each says the other’s ox did the damage. Same flags. When two oxen pursued and it is not known which did the damage, both owners are exempt; liability needs an identified ox. -/
namespace Talmud.YourOxDamagedClaims
open Catalog

def paragraph8 : List String := ["נכסים", "המיוחדין", "למעוטי", "מאי", "אמר", "רב", "יהודה", "למעוטי", "זה", "אומר", "שורך", "הזיק", "וזה", "אומר", "שורך", "הזיק"]
def paragraph9 : List String := ["הא", "תני", "לקמן", "היו", "שנים", "רודפין", "אחר", "אחד", "זה", "אומר", "שורך", "הזיק", "וזה", "אומר", "שורך", "הזיק", "שניהם", "פטורין", "תני", "והדר", "מפרש"]

def words : List String := paragraph8 ++ paragraph9
abbrev liable (identified twoPursuers : Bool) : Bool := identified && !twoPursuers

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 9 = ["למעוטי", "זה", "אומר", "שורך", "הזיק", "וזה", "אומר", "שורך", "הזיק"]) ∧
    (liable i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 32).take 2 = ["שניהם", "פטורין"]) ∧
    (liable i p = true ↔ i = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.YourOxDamagedClaims
