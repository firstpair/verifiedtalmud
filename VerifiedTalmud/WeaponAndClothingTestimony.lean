import VerifiedTalmud.Catalog
/-! 30b:26. The flags record whether the two witnesses agree on the weapon and on the color of the clothing. Only the weapon matters in this model of the two examples. -/
namespace Talmud.WeaponAndClothingTestimony
open Catalog

def words : List String := ["וארנקי", "שחורה", "בדיני", "נפשות", "לא", "והאמר", "רב", "חסדא", "אחד", "אומר", "בסייף", "הרגו", "ואחד", "אומר", "בארירן", "הרגו", "אין", "זה", "נכון", "אחד", "אומר", "כליו", "שחורים", "ואחד", "אומר", "כליו", "לבנים", "הרי", "זה", "נכון"]

abbrev consistent (weaponSame _clothesSame : Bool) := weaponSame

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 1 = ["חסדא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 11 = ["אחד", "אומר", "בסייף", "הרגו", "ואחד", "אומר", "בארירן", "הרגו", "אין", "זה", "נכון"]) ∧
    (consistent false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 19).take 11 = ["אחד", "אומר", "כליו", "שחורים", "ואחד", "אומר", "כליו", "לבנים", "הרי", "זה", "נכון"]) ∧
    (consistent w false = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WeaponAndClothingTestimony
