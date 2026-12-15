import VerifiedTalmud.Catalog
/-! 53a:20. The first role belongs to Solomon. Nathan is the messenger in the quoted verse. The Hebrew name Yedidya contains the exact opening word yadid followed by two letters. -/
namespace Talmud.SolomonAndTheNameYedidya
open Catalog

def words : List String := ["יבא", "ידיד", "זה", "שלמה", "המלך", "דכתיב", "(שמואל", "ב", "יב,", "כה)", "וישלח", "ביד", "נתן", "הנביא", "ויקרא", "שמו", "ידידיה", "בעבור", "ה'"]

abbrev roles := («king-solomon»,«natan»)
abbrev nameForm := "ידיד" ++ "יה"

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 3).take 2 = ["שלמה", "המלך"]) else
  if p = «natan» then decide ((words.drop 12).take 2 = ["נתן", "הנביא"]) else
  false

theorem textualCase  :
    (inPassage «king-solomon» = true ∧
     inPassage «natan» = true ∧
     (words.drop 0).take 5 = ["יבא", "ידיד", "זה", "שלמה", "המלך"] ∧
     (words.drop 10).take 4 = ["וישלח", "ביד", "נתן", "הנביא"]) ∧
    (roles.1 = «king-solomon» ∧ roles.2 = «natan» ∧ roles.1 ≠ roles.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-solomon» = true ∧
     inPassage «natan» = true ∧
     (words.drop 14).take 3 = ["ויקרא", "שמו", "ידידיה"]) ∧
    (words[1]? = some "ידיד" ∧ words.contains nameForm = true ∧ nameForm.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SolomonAndTheNameYedidya
