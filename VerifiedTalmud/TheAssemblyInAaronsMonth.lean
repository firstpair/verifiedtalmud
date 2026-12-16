import VerifiedTalmud.Catalog
/-! 12a:7. Nahshon identifies the lineage and Aaron’s death identifies Av. The reply allows calculation before the new year while withholding publication. Consider only the timing restriction raised here. Computation remains available on either side of the boundary. -/
namespace Talmud.TheAssemblyInAaronsMonth
open Catalog

def words : List String := ["ועמוסי", "יריכי", "נחשון", "בקשו", "לקבוע", "נציב", "אחד", "ולא", "הניחן", "אדומי", "הלז", "אבל", "בעלי", "אסופות", "נאספו", "וקבעו", "לו", "נציב", "אחד", "בירח", "שמת", "בו", "אהרן", "הכהן", "חשובי", "מחשבי", "גלויי", "לא", "מגלו"]

abbrev allowed219 (early publicAct : Bool) := !early || !publicAct

def inPassage (p : Person) : Bool :=
  if p = «nachshon-ben-aminadav» then decide ((words.drop 2).take 1 = ["נחשון"]) else
  if p = «aaron» then decide ((words.drop 22).take 1 = ["אהרן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «nachshon-ben-aminadav» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 0).take 3 = ["ועמוסי", "יריכי", "נחשון"] ∧
     (words.drop 19).take 5 = ["בירח", "שמת", "בו", "אהרן", "הכהן"] ∧
     (words.drop 24).take 2 = ["חשובי", "מחשבי"]) ∧
    (allowed219 true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «nachshon-ben-aminadav» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 24).take 5 = ["חשובי", "מחשבי", "גלויי", "לא", "מגלו"]) ∧
    (allowed219 e false = true ∧ (allowed219 e true = true ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheAssemblyInAaronsMonth
