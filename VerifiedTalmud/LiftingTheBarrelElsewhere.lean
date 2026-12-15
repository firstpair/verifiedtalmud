import VerifiedTalmud.Catalog
/-! 142b:11. The flags mark that the barrel stands in a storeroom and that glass vessels are beneath it. In either case he lifts it elsewhere and tilts it. Rabbi Yosei of the baraita is taken as the Tanna Rabbi Yose ben Ḥalafta. The flags mark that he took what he needed and that he had lifted it. Then he returns it to its place. -/
namespace Talmud.LiftingTheBarrelElsewhere
open Catalog

def words : List String := ["היתה", "בין", "החביות", "מגביה:", "תניא", "רבי", "יוסי", "אומר", "היתה", "החבית", "מונחת", "באוצר", "או", "שהיו", "כלי", "זכוכית", "מונחין", "תחתיה", "מגביה", "למקום", "אחר", "ומטה", "על", "צדה", "והיא", "נופלת", "ונוטל", "הימנה", "מה", "שצריך", "לו", "ומחזירה", "למקומה:"]

abbrev liftsElsewhere (inStoreroom glassBelow : Bool) : Bool := inStoreroom || glassBelow
abbrev putsBack (tookNeeded lifted : Bool) : Bool := tookNeeded && lifted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 8 = ["מגביה", "למקום", "אחר", "ומטה", "על", "צדה", "והיא", "נופלת"]) ∧
    (liftsElsewhere s g = true ↔ s = true ∨ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence (t l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 7 = ["ונוטל", "הימנה", "מה", "שצריך", "לו", "ומחזירה", "למקומה:"]) ∧
    (putsBack t l = true → t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.LiftingTheBarrelElsewhere
