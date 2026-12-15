import VerifiedTalmud.Catalog
/-! 31b:23. The first flag marks the red heifer, the second that another animal was slaughtered together with it. Rava says that according to all opinions the heifer is unfit when another animal is slaughtered with it. -/
namespace Talmud.HeiferSlaughteredWithAnotherAnimal
open Catalog

def words : List String := ["אמר", "רבא", "שחט", "פרה", "ושחט", "בהמה", "אחרת", "עמה", "לדברי", "הכל", "פסולה"]

abbrev heiferValid (heifer otherWith : Bool) : Bool := heifer && !otherWith

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["שחט", "פרה", "ושחט", "בהמה", "אחרת", "עמה"]) ∧
    (heiferValid true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["לדברי", "הכל", "פסולה"]) ∧
    (heiferValid true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeiferSlaughteredWithAnotherAnimal
