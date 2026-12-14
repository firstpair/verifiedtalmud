import VerifiedTalmud.Catalog
/-! 113a:12. Count each of the three descriptions once. Let w be the wine at kiddush, k the amount used then and h the amount left over. -/
namespace Talmud.ThreeInheritorsCount
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "שלשה", "מנוחלי", "העוה\"ב", "אלו", "הן", "הדר", "בא\"י", "והמגדל", "בניו", "לתלמוד", "תורה", "והמבדיל", "על", "היין", "במוצאי", "שבתות", "מאי", "היא", "דמשייר", "מקידושא", "לאבדלתא"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אמר", "רבי", "יוחנן", "שלשה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k h w : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 3 = ["דמשייר", "מקידושא", "לאבדלתא"]) ∧
    (k + h = w → h ≤ w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeInheritorsCount
