import VerifiedTalmud.Catalog
/-! 117b:3. The first flag records that the owner is anxious about his property; the second that there is a fire he might come to extinguish. One vessel may be placed under it, but not a second one; Abaye asks what decree applies there. -/
namespace Talmud.BarrelBrokenOnTheRoof
open Catalog

def words : List String := ["גמ׳", "מכדי", "בהיתרא", "קטרח", "נציל", "טפי", "אמר", "רבא", "מתוך", "שאדם", "בהול", "על", "ממונו", "אי", "שרית", "ליה", "אתי", "לכבויי", "א\"ל", "אביי", "אלא", "הא", "דתניא", "נשברה", "לו", "חבית", "בראש", "גגו", "מביא", "כלי", "ומניח", "תחתיה", "ובלבד", "שלא", "יביא", "כלי", "אחר", "ויקלוט", "כלי", "אחר", "ויצרף", "התם", "מאי", "גזירה", "איכא", "ה\"נ", "גזירה", "שמא", "יביא", "כלי", "דרך", "רה\"ר"]

abbrev decreeApplies (anxiousForMoney fireRisk : Bool) := anxiousForMoney && fireRisk
abbrev mayBringVessels (count : Nat) : Bool := decide (count ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 3 = ["אמר", "רבא", "מתוך"]) else
  if p = «abaye» then decide ((words.drop 19).take 4 = ["אביי", "אלא", "הא", "דתניא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 5 = ["מתוך", "שאדם", "בהול", "על", "ממונו"]) ∧
    (decreeApplies true f = f ∧ decreeApplies false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 32).take 5 = ["ובלבד", "שלא", "יביא", "כלי", "אחר"]) ∧
    (mayBringVessels 1 = true ∧ mayBringVessels 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarrelBrokenOnTheRoof
