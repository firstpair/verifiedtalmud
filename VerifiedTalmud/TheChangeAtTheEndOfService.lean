import VerifiedTalmud.Catalog
/-! 28a:14. For the specific relationship described, count time from the beginning of service and use the end of service as the first excluded instant. With the stated relationship and endpoint fixed, any permitted time precedes any excluded time. -/
namespace Talmud.TheChangeAtTheEndOfService
open Catalog

def words : List String := ["ר\"נ", "בר", "יצחק", "אמר", "בעבד", "שמסר", "לו", "רבו", "שפחה", "כנענית", "עד", "האידנא", "היתירא", "והשתא", "איסורא"]

abbrev permitted110 (term t : Nat) := t < term

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (e t : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 4 = ["ר\"נ", "בר", "יצחק", "אמר"] ∧
     (words.drop 10).take 5 = ["עד", "האידנא", "היתירא", "והשתא", "איסורא"]) ∧
    (permitted110 e t ∧ ¬ permitted110 e (t+1) ↔ e = t+1) := by
  refine ⟨by decide, ?_⟩
  unfold permitted110
  omega

theorem consequence (e a b : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 5 = ["עד", "האידנא", "היתירא", "והשתא", "איסורא"]) ∧
    (permitted110 e a → ¬ permitted110 e b → a < b) := by
  refine ⟨by decide, ?_⟩
  unfold permitted110
  omega

end Talmud.TheChangeAtTheEndOfService
