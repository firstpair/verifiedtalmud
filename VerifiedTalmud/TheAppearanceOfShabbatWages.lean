import VerifiedTalmud.Catalog
import VerifiedTalmud.TerapaiqinConversion
/-! 64b:1. Rabbi Hiyya bar Yosef’s question to Shmuel crosses from 64a:13. An addition looks like wages while a reduction does not. Apply Rabbi Yehuda’s preceding conversion as a comparison. In half-ma’a units at three per day for an increase, count six days. Seven at this same hypothetical rate would exceed the stated total. -/
namespace Talmud.TheAppearanceOfShabbatWages
open Catalog

def words : List String := ["מיחזי", "כשכר", "שבת"]

abbrev days1665 (increase : Bool) : Nat := if increase then 6 else 7
abbrev weekly1665 := Talmud.TerapaiqinConversion.total «rabbi-yehudah-b-ilai» 3
def inPassage (p : Person) : Bool := [«rav-hiyya-b-yosef»,«shmuel-(amora)»].contains p

theorem textualCase (i : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["מיחזי", "כשכר", "שבת"]) ∧
    (days1665 i < 7 ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["מיחזי", "כשכר", "שבת"]) ∧
    (3 * days1665 true = weekly1665 ∧ 3 * 7 = weekly1665 + 3) := by
  refine ⟨by decide, ?_⟩
  simp [days1665,weekly1665,Talmud.TerapaiqinConversion.total]

end Talmud.TheAppearanceOfShabbatWages
