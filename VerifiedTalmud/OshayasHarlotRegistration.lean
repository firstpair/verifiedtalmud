import VerifiedTalmud.Catalog
/-! 90a:1–2. The flags mark that the offering is of lesser sanctity and that one follows Rabbi Yosei HaGelili, who holds such offerings are the owner’s property. Only together do they make the animal the owner’s money, which is the reading Abaye would have given. The flags mark that the object is the Paschal lamb itself and that it is the money set aside for it. On Abaye’s presumption about Rebbi, one keeps no right in the lamb but certainly keeps one in the money. -/
namespace Talmud.OshayasHarlotRegistration
open Catalog

def paragraph1 : List String := ["אמר", "אביי", "אי", "לאו", "דאוקמיה", "רבי", "אושעיא", "לההיא", "בממנה", "זונה", "על", "פסחו", "ורבי", "היא", "הוה", "מוקמינא", "לה", "לההיא", "בקדשים", "קלים", "ואליבא", "דרבי", "יוסי", "הגלילי", "דאמר", "קדשים", "קלים", "ממון", "בעלים", "הוא"]
def paragraph2 : List String := ["אבל", "בפסח", "לא", "משייר", "איניש", "במעות", "ודאי", "משייר", "איניש", "דמעיקרא", "כי", "מפריש", "להו", "אדעתא", "דהכי", "מפריש", "להו"]

def words : List String := paragraph1 ++ paragraph2
abbrev ownersMoney (lesserSanctity followsYoseHagelili : Bool) : Bool := lesserSanctity && followsYoseHagelili
abbrev retainsRight (isLamb isMoney : Bool) : Bool := !isLamb && isMoney

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 6).take 1 = ["אושעיא"]) else
  if p = «rabi» then decide ((words.drop 12).take 2 = ["ורבי", "היא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 23).take 1 = ["הגלילי"]) else
  false

theorem textualCase (l y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 24).take 6 = ["דאמר", "קדשים", "קלים", "ממון", "בעלים", "הוא"]) ∧
    (ownersMoney l y = true ↔ l = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases y <;> decide

theorem consequence (l m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 30).take 9 = ["אבל", "בפסח", "לא", "משייר", "איניש", "במעות", "ודאי", "משייר", "איניש"]) ∧
    (retainsRight l m = true ↔ l = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

end Talmud.OshayasHarlotRegistration
