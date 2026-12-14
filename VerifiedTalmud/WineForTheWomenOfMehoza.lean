import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 65a:11–12. The flags record her request and the local custom; he knew that the people of Meḥoza drink wine. Count sustenance, wine and silks once each. -/
namespace Talmud.WineForTheWomenOfMehoza
open Catalog

def paragraph11 : List String := ["דביתהו", "דרב", "יוסף", "בריה", "דרבא", "אתאי", "לקמיה", "דרב", "נחמיה", "בריה", "דרב", "יוסף", "אמרה", "ליה", "פסוק", "לי", "מזוני", "פסק", "לה", "פסוק", "לי", "חמרא", "פסק", "לה", "אמר", "לה", "ידענא", "בהו", "בבני", "מחוזא", "דשתו", "חמרא"]
def paragraph12 : List String := ["דביתהו", "דרב", "יוסף", "בריה", "דרב", "מנשיא", "מדויל", "אתאי", "לקמיה", "דרב", "יוסף", "א\"ל", "פסוק", "לי", "מזוני", "פסק", "לה", "פסוק", "לי", "חמרא", "פסק", "לה", "פסוק", "לי", "שיראי", "אמר", "לה", "שיראי", "למה", "אמרה", "ליה", "לך", "ולחברך", "ולחברורך:"]

def words : List String := paragraph11 ++ paragraph12
abbrev wineAllotted (asked localCustom : Bool) := asked && localCustom

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-rava» then decide ((words.drop 1).take 4 = ["דרב", "יוסף", "בריה", "דרבא"]) else
  if p = «rav-nehemyah-b-rav-yosef» then decide ((words.drop 8).take 4 = ["נחמיה", "בריה", "דרב", "יוסף"]) else
  if p = «rav-yosef-b-rav-menashya-of-dvil» then decide ((words.drop 34).take 5 = ["יוסף", "בריה", "דרב", "מנשיא", "מדויל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 40).take 3 = ["לקמיה", "דרב", "יוסף"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rav-nehemyah-b-rav-yosef» = true ∧
     inPassage «rav-yosef-b-rav-menashya-of-dvil» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 26).take 6 = ["ידענא", "בהו", "בבני", "מחוזא", "דשתו", "חמרא"]) ∧
    (wineAllotted a c = true ↔ a = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (m w s : Nat) :
    (inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rav-nehemyah-b-rav-yosef» = true ∧
     inPassage «rav-yosef-b-rav-menashya-of-dvil» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 54).take 3 = ["פסוק", "לי", "שיראי"]) ∧
    (m = 1 → w = 1 → s = 1 → m + w + s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WineForTheWomenOfMehoza
