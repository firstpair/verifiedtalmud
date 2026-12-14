import VerifiedTalmud.Catalog
/-! 58b:5. Model only the additional price exception in this teaching. Any listed item qualifies in wartime. For an item on the list, removing the wartime premise removes this particular basis for exemption. -/
namespace Talmud.BeteraWartimeException
open Catalog

def words : List String := ["תניא", "ר'", "יהודה", "בן", "בתירא", "אומר", "אף", "המוכר", "סוס", "וסייף", "וחטיטום", "במלחמה", "אין", "להם", "אונאה", "מפני", "שיש", "בהן", "חיי", "נפש:"]

abbrev wartimeException (war horse sword thirdItem : Bool) := war && (horse || sword || thirdItem)

theorem textualCase (h s t : Bool) :
    ((words.drop 6).take 6 = ["אף", "המוכר", "סוס", "וסייף", "וחטיטום", "במלחמה"]) ∧
    (wartimeException true h s t = false ↔ h = false ∧ s = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> cases t <;> decide

theorem consequence (h s t : Bool) :
    ((words.drop 12).take 8 = ["אין", "להם", "אונאה", "מפני", "שיש", "בהן", "חיי", "נפש:"]) ∧
    (wartimeException true h s t ≠ wartimeException false h s t ↔ h = true ∨ s = true ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> cases t <;> decide

end Talmud.BeteraWartimeException
