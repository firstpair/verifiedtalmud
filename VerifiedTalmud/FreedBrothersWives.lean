import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 97b:9. Rav Aḥa bar Yaakov permitted them to marry each other’s wives and Rav Sheshet forbade it. His reply to Rava maintains the permission. -/
namespace Talmud.FreedBrothersWives
open Catalog

def words : List String := ["גמ׳", "בני", "יודן", "אמתא", "אשתחרור", "שרא", "להו", "רב", "אחא", "בר", "יעקב", "למינסב", "נשי", "דהדדי", "אמר", "ליה", "רבא", "והא", "רב", "ששת", "אסר", "א\"ל", "הוא", "אסר", "ואנא", "שרינא"]

abbrev achaRule (_freed : Bool) := true
abbrev sheshetRule (_freed : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «yudan-mother-of-the-freed-brothers» then decide ((words.drop 1).take 4 = ["בני", "יודן", "אמתא", "אשתחרור"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 8).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["רבא"]) else
  if p = «rav-sheshet» then decide ((words.drop 19).take 1 = ["ששת"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «yudan-mother-of-the-freed-brothers» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 9 = ["שרא", "להו", "רב", "אחא", "בר", "יעקב", "למינסב", "נשי", "דהדדי"]) ∧
    (achaRule f ≠ sheshetRule f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «yudan-mother-of-the-freed-brothers» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 22).take 4 = ["הוא", "אסר", "ואנא", "שרינא"]) ∧
    (achaRule f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FreedBrothersWives
