import VerifiedTalmud.Catalog
/-! 17a:11–12. The first flag is the concern for a man shielding his sister’s daughter, the second the concern for the produce of her property. Reish Lakish gives the reason of the produce. The date is idle only if neither concern applies. -/
namespace Talmud.WhyBillsOfDivorceAreDated
open Catalog

def paragraph11 : List String := ["גמ׳", "איתמר", "מפני", "מה", "תיקנו", "זמן", "בגיטין", "רבי", "יוחנן", "אמר", "משום", "בת", "אחותו"]
def paragraph12 : List String := ["ריש", "לקיש", "אמר", "משום", "פירות"]

def words : List String := paragraph11 ++ paragraph12
abbrev dateServes (niece produce : Bool) := niece || produce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 3 = ["ריש", "לקיש", "אמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 3 = ["משום", "בת", "אחותו"]) ∧
    (dateServes true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 2 = ["משום", "פירות"]) ∧
    (dateServes n p = false ↔ (n = false ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases p <;> decide

end Talmud.WhyBillsOfDivorceAreDated
