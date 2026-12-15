import VerifiedTalmud.Catalog
/-! 76a:2. Record mention of pulling, delivery and a bill of sale in order. Track listed methods without deciding sufficiency. Read Rabbi Natan’s paired wording as stated in the reconstruction before further discussion. -/
namespace Talmud.ShipAndDocumentInTheRestoredBaraita
open Catalog

def words : List String := ["אותיות", "מאן", "דכר", "שמייהו", "חסורי", "מחסרא", "והכי", "קתני", "ספינה", "נקנית", "במשיכה", "ואותיות", "במסירה", "רבי", "נתן", "אומר", "ספינה", "ואותיות", "נקנות", "במשיכה", "ובשטר"]

abbrev methods (natan ship : Bool) := (natan || ship, !natan && !ship, natan)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 13).take 2 = ["רבי", "נתן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 4).take 9 = ["חסורי", "מחסרא", "והכי", "קתני", "ספינה", "נקנית", "במשיכה", "ואותיות", "במסירה"]) ∧
    ((methods false s).2.1 = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 13).take 8 = ["רבי", "נתן", "אומר", "ספינה", "ואותיות", "נקנות", "במשיכה", "ובשטר"]) ∧
    (methods n true = methods n false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ShipAndDocumentInTheRestoredBaraita
