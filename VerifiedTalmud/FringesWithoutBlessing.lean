import VerifiedTalmud.Catalog
/-! 42a:13. The first flag selects Rav’s ruling; the second records that the strings are being attached. Rav Adda bar Ahava, who was blessing, is not linked because two sages bear that name. The same flags, with Rav’s ruling set aside. -/
namespace Talmud.FringesWithoutBlessing
open Catalog

def words : List String := ["רב", "נחמן", "אשכחיה", "לרב", "אדא", "בר", "אהבה", "רמי", "חוטי", "וקא", "מברך", "לעשות", "ציצית", "א\"ל", "מאי", "ציצי", "שמענא", "הכי", "אמר", "רב", "ציצית", "אין", "צריכה", "ברכה"]

abbrev blessingSaid (ravView attaching : Bool) := !ravView && attaching

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["רב", "נחמן", "אשכחיה"]) else
  if p = «rav» then decide ((words.drop 18).take 3 = ["אמר", "רב", "ציצית"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 4 = ["ציצית", "אין", "צריכה", "ברכה"]) ∧
    (blessingSaid true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["רמי", "חוטי", "וקא", "מברך", "לעשות", "ציצית"]) ∧
    (blessingSaid false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FringesWithoutBlessing
