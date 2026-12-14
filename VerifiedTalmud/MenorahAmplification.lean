import VerifiedTalmud.Catalog
/-! 50b:7. Count the amplification before the restricting phrase and the one after it. The flag marks an earthenware candelabrum. Everything else is included by the amplification. -/
namespace Talmud.MenorahAmplification
open Catalog

def words : List String := ["ר'", "יוסי", "בר", "יהודה", "דריש", "ריבויי", "ומיעוטי", "ועשית", "מנורת", "ריבה", "זהב", "טהור", "מיעט", "מקשה", "תעשה", "המנורה", "חזר", "וריבה", "ריבה", "ומיעט", "וריבה", "ריבה", "הכל", "מאי", "רבי", "רבי", "כל", "מילי", "מאי", "מיעט", "מיעט", "של", "חרס"]

abbrev included (earthenware : Bool) := !earthenware

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 1).take 3 = ["יוסי", "בר", "יהודה"]) else
  false

theorem textualCase (a b m : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 18).take 5 = ["ריבה", "ומיעט", "וריבה", "ריבה", "הכל"]) ∧
    (a = 1 → b = 1 → m = 1 → a + b = 2 ∧ m < a + b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 30).take 3 = ["מיעט", "של", "חרס"]) ∧
    (included e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MenorahAmplification
