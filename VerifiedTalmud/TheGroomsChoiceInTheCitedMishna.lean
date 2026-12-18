import VerifiedTalmud.Catalog
/-! 17b:6. The lemma abbreviates the mishna. Follow the aligned text and the contrast at 17b:7 on voluntary recitation of Shema on the first night. Rabban Shimon ben Gamliel is the restrictive voice in the transmitted reading. Leave the later proposal to reverse one attribution undecided. Compare the exercise of the option. -/
namespace Talmud.TheGroomsChoiceInTheCitedMishna
open Catalog

def words : List String := ["חתן", "אם", "רוצה", "לקרות", "וכו':"]

abbrev recite1561 (restrict wants : Bool) := !restrict && wants
def inPassage (p : Person) : Bool := [«rabban-shimon-b-gamliel-(ii)»].contains p

theorem textualCase (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 5 = ["חתן", "אם", "רוצה", "לקרות", "וכו':"]) ∧
    (recite1561 false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 5 = ["חתן", "אם", "רוצה", "לקרות", "וכו':"]) ∧
    (recite1561 false w ≠ recite1561 true w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheGroomsChoiceInTheCitedMishna
