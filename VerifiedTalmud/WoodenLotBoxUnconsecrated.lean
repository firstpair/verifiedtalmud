import VerifiedTalmud.Catalog
/-! 39a:10. A sacred vessel is not made of wood, so a wooden box must stay unconsecrated. Ravina is not linked because the name has two bearers. The second flag marks the principle that the Torah spares the money of Israel. -/
namespace Talmud.WoodenLotBoxUnconsecrated
open Catalog

def words : List String := ["מתקיף", "לה", "רבינא", "בשלמא", "אינה", "מחזקת", "אלא", "שתי", "ידים", "כי", "היכי", "דלא", "ליכוין", "ולישקול", "אלא", "של", "חול", "נקדשה", "אם", "כן", "הוה", "לה", "כלי", "שרת", "של", "עץ", "וכלי", "שרת", "דעץ", "לא", "עבדינן", "ונעבדה", "דכסף", "ונעבדה", "דזהב", "התורה", "חסה", "על", "ממונן", "של", "ישראל"]

abbrev properVessel (consecrated wooden : Bool) := !(consecrated && wooden)
abbrev madeOfMetal (wouldBeConsecrated sparesMoney : Bool) := wouldBeConsecrated && !sparesMoney

theorem textualCase (w : Bool) :
    ((words.drop 26).take 5 = ["וכלי", "שרת", "דעץ", "לא", "עבדינן"]) ∧
    (properVessel true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    ((words.drop 35).take 6 = ["התורה", "חסה", "על", "ממונן", "של", "ישראל"]) ∧
    (madeOfMetal true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WoodenLotBoxUnconsecrated
