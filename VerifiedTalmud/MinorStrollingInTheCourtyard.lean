import VerifiedTalmud.Catalog
/-! 108a:10. The flags record that she is a priest’s daughter and that she immersed. Rabbi Elazar of the mishna has namesakes and is not linked. The first flag says the minor’s marriage counts, the second that she goes back to eating teruma. A view is consistent here when exactly one of the two holds; Rabbi Elazar denies the marriage and lets her eat. -/
namespace Talmud.MinorStrollingInTheCourtyard
open Catalog

def words : List String := ["רבי", "אלעזר", "אומר", "וכו':", "אמר", "רב", "יהודה", "אמר", "שמואל", "חוזרני", "על", "כל", "צדדי", "חכמים", "ולא", "מצאתי", "אדם", "שהשוה", "מדותיו", "בקטנה", "כרבי", "אלעזר", "שעשאה", "רבי", "אלעזר", "כמטיילת", "עמו", "בחצר", "ועומדת", "מחיקו", "וטובלת", "ואוכלת", "בתרומה", "לערב"]

abbrev eatsTeruma (priestsDaughter immersed : Bool) := priestsDaughter && immersed
abbrev consistent (marriageCounts eatsAgain : Bool) := marriageCounts != eatsAgain

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 3 = ["אמר", "שמואל", "חוזרני"]) else
  false

theorem textualCase (p i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 6 = ["ועומדת", "מחיקו", "וטובלת", "ואוכלת", "בתרומה", "לערב"]) ∧
    (eatsTeruma p i = true ↔ p = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 6 = ["ולא", "מצאתי", "אדם", "שהשוה", "מדותיו", "בקטנה"]) ∧
    (consistent false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MinorStrollingInTheCourtyard
