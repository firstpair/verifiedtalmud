import VerifiedTalmud.Catalog
/-! 99b:18–19. The flags say the offerings come on account of the Paschal offering and that the ruling is taught explicitly. Without it one would treat them as the Paschal offering itself, which an acute mourner offers. Rabbi Shimon is named only in the English. No; Rav Mari offers another. The flags count the explicit-teaching answer and Rav Mari’s; the content of his answer follows after the span. -/
namespace Talmud.PeaceOfferingsForThePesachMourner
open Catalog

def paragraph18 : List String := ["דאי", "לא", "תנא", "שלמים", "הבאין", "מחמת", "פסח", "סלקא", "דעתך", "אמינא", "הואיל", "ומחמת", "פסח", "אתי", "כגופיה", "דפסח", "דמי", "קמ\"ל"]
def paragraph19 : List String := ["רב", "מרי", "אמר"]

def words : List String := paragraph18 ++ paragraph19
abbrev mournerMayOffer (comesForPesach taughtExplicitly : Bool) : Bool := comesForPesach && !taughtExplicitly
abbrev resolutions (explicitTeaching ravMari : Bool) : Nat := (if explicitTeaching then 1 else 0) + (if ravMari then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 18).take 3 = ["רב", "מרי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 10).take 7 = ["הואיל", "ומחמת", "פסח", "אתי", "כגופיה", "דפסח", "דמי"]) ∧
    (mournerMayOffer true false = true ∧ mournerMayOffer true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 18).take 3 = ["רב", "מרי", "אמר"]) ∧
    (resolutions true true = 2 ∧ resolutions true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeaceOfferingsForThePesachMourner
