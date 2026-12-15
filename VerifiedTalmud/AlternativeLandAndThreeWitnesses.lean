import VerifiedTalmud.Catalog
/-! 46b:8–10. Test only the financial interest at issue. The first two entries use other collectible land belonging to the debtor. For the third entry count qualifying alternative land bought by the second buyer from the same seller. The three examples are separate cases. -/
namespace Talmud.AlternativeLandAndThreeWitnesses
open Catalog

def paragraph8 : List String := ["(עמלק", "סימן)"]
def paragraph9 : List String := ["תנו", "רבנן", "ערב", "מעיד", "ללוה", "והוא", "דאית", "ליה", "ארעא", "אחריתי", "מלוה", "מעיד", "ללוה", "והוא", "דאית", "ליה", "ארעא", "אחריתי"]
def paragraph10 : List String := ["לוקח", "ראשון", "מעיד", "ללוקח", "שני", "והוא", "דאית", "ליה", "ארעא", "אחריתי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev admissible (debtorLand buyerLand : Bool) := [debtorLand, debtorLand, buyerLand]

theorem textualCase (d b : Bool) :
    ((words.drop 4).take 8 = ["ערב", "מעיד", "ללוה", "והוא", "דאית", "ליה", "ארעא", "אחריתי"] ∧
     (words.drop 12).take 8 = ["מלוה", "מעיד", "ללוה", "והוא", "דאית", "ליה", "ארעא", "אחריתי"]) ∧
    ((admissible d b).take 2 = [true,true] ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem consequence (d b : Bool) :
    ((words.drop 20).take 10 = ["לוקח", "ראשון", "מעיד", "ללוקח", "שני", "והוא", "דאית", "ליה", "ארעא", "אחריתי"]) ∧
    (admissible d b = [false,false,true] ↔ d = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

end Talmud.AlternativeLandAndThreeWitnesses
