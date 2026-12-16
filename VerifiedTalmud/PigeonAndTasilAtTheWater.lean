import VerifiedTalmud.Catalog
/-! 62b:1. In the example it sips without any water falling back into the vessel. Rabbi Zeira distinguishes the return of water by the tasil from the ordinary pigeon’s behavior. -/
namespace Talmud.PigeonAndTasilAtTheWater
open Catalog

def words : List String := ["פוסלין", "מי", "חטאת", "חוץ", "מן", "היונה", "מפני", "שמוצצת", "ואם", "איתא", "ליתני", "חוץ", "מיונה", "ותסיל", "א\"ר", "זירא", "זה", "מוצץ", "ומקיא", "וזה", "מוצץ", "ואינו", "מקיא"]

abbrev spoiled583 (sips returnsWater : Bool) := !sips || returnsWater

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 14).take 2 = ["א\"ר", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 5 = ["חוץ", "מן", "היונה", "מפני", "שמוצצת"]) ∧
    (spoiled583 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 16).take 7 = ["זה", "מוצץ", "ומקיא", "וזה", "מוצץ", "ואינו", "מקיא"]) ∧
    (spoiled583 true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PigeonAndTasilAtTheWater
