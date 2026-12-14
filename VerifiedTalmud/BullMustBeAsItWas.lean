import VerifiedTalmud.Catalog
/-! 25b:13–14. The offering is disqualified. The first flag says it was blemished first, the second that the blood was collected afterward. “The blood of the bull”: a bull as it already was, unblemished, when the blood was collected; blood collected before the blemish is fit. -/
namespace Talmud.BullMustBeAsItWas
open Catalog

def paragraph13 : List String := ["אמר", "רבי", "זירא", "אמר", "רבי", "הצורם", "אזן", "הפר", "ואח\"כ", "קיבל", "דמו", "פסול", "שנאמר", "(ויקרא", "ד,", "ה)", "ולקח", "מדם", "הפר", "פר", "שהיה", "כבר"]
def paragraph14 : List String := ["אשכחן", "קדשי", "קדשים", "קדשים", "קלים", "מנלן"]

def words : List String := paragraph13 ++ paragraph14
abbrev fitBlood (blemishedFirst receivedAfter : Bool) : Bool := !(blemishedFirst && receivedAfter)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "זירא", "אמר", "רבי"]) else
  if p = «rabi» then decide ((words.drop 2).take 4 = ["זירא", "אמר", "רבי", "הצורם"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 7 = ["הצורם", "אזן", "הפר", "ואח\"כ", "קיבל", "דמו", "פסול"]) ∧
    (fitBlood true true = false ∧ fitBlood false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 19).take 3 = ["פר", "שהיה", "כבר"]) ∧
    (fitBlood b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BullMustBeAsItWas
