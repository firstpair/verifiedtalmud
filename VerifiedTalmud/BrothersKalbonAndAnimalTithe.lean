import VerifiedTalmud.Catalog
/-! 39b:5–6. The flags mark brothers liable for the exchange surcharge, as after division, and a flock inherited jointly. Then they are exempt from the animal tithe, showing they are not heirs by clarification. The flags mark brothers liable for the animal tithe, as before division, and division of the estate. Then they are exempt from the surcharge. -/
namespace Talmud.BrothersKalbonAndAnimalTithe
open Catalog

def paragraph5 : List String := ["וסבר", "רב", "נחמן", "יש", "ברירה", "והתנן", "האחין", "השותפין", "כשחייבין", "בקלבון", "פטורין", "ממעשר", "בהמה"]
def paragraph6 : List String := ["וכשחייבין", "במעשר", "בהמה", "פטורין", "מן", "הקלבון"]

def words : List String := paragraph5 ++ paragraph6
abbrev titheDue (kalbonDue jointlyInherited : Bool) := !kalbonDue && jointlyInherited
abbrev kalbonOwed (titheOwed divided : Bool) := !titheOwed && divided

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["וסבר", "רב", "נחמן"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 7 = ["האחין", "השותפין", "כשחייבין", "בקלבון", "פטורין", "ממעשר", "בהמה"]) ∧
    (titheDue true j = false ∧ titheDue false true = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 3 = ["פטורין", "מן", "הקלבון"]) ∧
    (kalbonOwed true d = false ∧ kalbonOwed false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BrothersKalbonAndAnimalTithe
