import VerifiedTalmud.Catalog
/-! 87a:8–9. The first flag marks bread such as teruma; the second marks food the priests receive from the table of the Most High, such as the breast and thigh. Rav Pappa excludes the same portions by a different reading. The daughters eat these portions only while they are with the priest; one who left by marrying an Israelite and came back no longer qualifies. -/
namespace Talmud.BreadOfHerFatherNotBreast
open Catalog

def paragraph8 : List String := ["רב", "ספרא", "אמר", "מלחם", "אביה", "תאכל", "לחם", "ולא", "בשר", "רב", "פפא", "אמר", "מלחם", "אביה", "תאכל", "לחם", "הקנוי", "לאביה", "פרט", "לחזה", "ושוק", "דמשלחן", "גבוה", "קא", "זכו"]
def paragraph9 : List String := ["ורבא", "אמר", "(ויקרא", "י,", "יד)", "ואת", "חזה", "התנופה", "ואת", "שוק", "התרומה", "תאכלו", "אתה", "ובניך", "ובנותיך", "אתך", "בזמן", "שאתך"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayEatReturning (bread fromHighTable : Bool) := bread && !fromHighTable
abbrev mayEatBreast (withFather leftAndReturned : Bool) := withFather && !leftAndReturned

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 0).take 2 = ["רב", "ספרא"]) else
  if p = «rav-pappa» then decide ((words.drop 9).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 25).take 1 = ["ורבא"]) else
  false

theorem textualCase (b h : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 3 = ["לחם", "ולא", "בשר"]) ∧
    (mayEatReturning b h = true ↔ (b = true ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

theorem consequence  :
    (inPassage «rav-safra» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 2 = ["בזמן", "שאתך"]) ∧
    (mayEatBreast true true = false ∧ mayEatBreast true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadOfHerFatherNotBreast
