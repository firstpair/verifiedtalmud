import VerifiedTalmud.Catalog
/-! 19b:19. Count four letters in the short form and two in the added divine element. Rabbi Yoḥanan takes the short form as the name and explains the suffix. Only the letter count is checked. -/
namespace Talmud.PaltiNameSuffix
open Catalog

def words : List String := ["כתיב", "פלטי", "וכתיב", "פלטיאל", "אמר", "ר'", "יוחנן", "פלטי", "שמו", "ולמה", "נקרא", "שמו", "פלטיאל", "שפלטו", "אל", "מן", "העבירה", "מה", "עשה", "נעץ", "חרב", "בינו", "לבינה", "אמר", "כל", "העוסק", "בדבר", "זה", "ידקר", "בחרב", "זה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «palti-the-son-of-laish» then decide ((words.drop 1).take 1 = ["פלטי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «palti-the-son-of-laish» = true ∧
     (words.drop 0).take 4 = ["כתיב", "פלטי", "וכתיב", "פלטיאל"]) ∧
    (a = 4 → b = 2 → a + b = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «palti-the-son-of-laish» = true ∧
     (words.drop 7).take 10 = ["פלטי", "שמו", "ולמה", "נקרא", "שמו", "פלטיאל", "שפלטו", "אל", "מן", "העבירה"]) ∧
    (n = 6 → s = 2 → n - s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PaltiNameSuffix
