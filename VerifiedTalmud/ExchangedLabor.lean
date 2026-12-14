import VerifiedTalmud.Catalog
/-! 11b:3. A true flag marks men’s work. The function gives the work imposed on those accustomed to it. The exchange swaps two kinds of work, so repeating it restores the original assignment. -/
namespace Talmud.ExchangedLabor
open Catalog

def words : List String := ["את", "כל", "עבודתם", "אשר", "עבדו", "בהם", "בפרך", "אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "שהיו", "מחליפין", "מלאכת", "אנשים", "לנשים", "ומלאכת", "נשים", "לאנשים", "ולמ\"ד", "נמי", "התם", "בפה", "רך", "הכא", "ודאי", "בפריכה"]

abbrev assigned (mensWork : Bool) := !mensWork

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 9).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 14).take 1 = ["יונתן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 15).take 8 = ["שהיו", "מחליפין", "מלאכת", "אנשים", "לנשים", "ומלאכת", "נשים", "לאנשים"]) ∧
    (assigned m ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 20).take 3 = ["ומלאכת", "נשים", "לאנשים"]) ∧
    (assigned (assigned m) = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ExchangedLabor
