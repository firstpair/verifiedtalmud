import VerifiedTalmud.Catalog
/-! 3b:10–11. Rav Ashi says no: the money might be needed to redeem captives. The flags mark a finished new building and materials ready. Rav Ashi: people do not sell their dwelling place, so once it is built the old one may come down. -/
namespace Talmud.RavinaAsksAboutTheOldSynagogue
open Catalog

def paragraph10 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "גבו", "זוזי", "ומחתי", "מאי", "אמר", "ליה", "דילמא", "מיתרמי", "להו", "פדיון", "שבויים", "ויהבי", "להו"]
def paragraph11 : List String := ["שריגי", "ליבני", "והדרי", "הודרי", "ומחתי", "כשורי", "מאי", "אמר", "ליה", "זמנין", "דמתרמי", "להו", "פדיון", "שבויים", "מזבני", "ויהבי", "להו", "א\"ה", "אפילו", "בנו", "נמי", "אמר", "ליה", "דירתיה", "דאינשי", "לא", "מזבני"]

def words : List String := paragraph10 ++ paragraph11
abbrev demolishOld (newBuilt materialsReady : Bool) : Bool := newBuilt

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 7 = ["דילמא", "מיתרמי", "להו", "פדיון", "שבויים", "ויהבי", "להו"]) ∧
    (demolishOld false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 40).take 4 = ["דירתיה", "דאינשי", "לא", "מזבני"]) ∧
    (demolishOld true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavinaAsksAboutTheOldSynagogue
