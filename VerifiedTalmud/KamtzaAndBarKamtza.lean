import VerifiedTalmud.Catalog
/-! 55b:15–16. The first flag marks the later period, the second that the owner can sue later. Then an owner let the Sicarius take the field, expecting to sue for it the next day. The flags mark the affair of Kamtza and the affair of Bar Kamtza. Jerusalem was destroyed because of the two together. -/
namespace Talmud.KamtzaAndBarKamtza
open Catalog

def paragraph15 : List String := ["בתרייתא", "אמרי", "האידנא", "לישקול", "למחר", "תבענא", "ליה", "בדינא:"]
def paragraph16 : List String := ["אמר", "רבי", "יוחנן", "מאי", "דכתיב", "(משלי", "כח,", "יד)", "אשרי", "אדם", "מפחד", "תמיד", "ומקשה", "לבו", "יפול", "ברעה", "אקמצא", "ובר", "קמצא", "חרוב", "ירושלים", "אתרנגולא", "ותרנגולתא", "חרוב", "טור", "מלכא", "אשקא", "דריספק", "חרוב", "ביתר"]

def words : List String := paragraph15 ++ paragraph16
abbrev takesNow (lateDecree canSueLater : Bool) : Bool := lateDecree && canSueLater
abbrev destroyedFor (kamtzaAffair barKamtzaAffair : Bool) : Bool := kamtzaAffair && barKamtzaAffair

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["רבי", "יוחנן"]) else
  if p = «bar-kamtza» then decide ((words.drop 25).take 2 = ["ובר", "קמצא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kamtza» = true ∧
     (words.drop 2).take 6 = ["האידנא", "לישקול", "למחר", "תבענא", "ליה", "בדינא:"]) ∧
    (takesNow true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kamtza» = true ∧
     (words.drop 24).take 5 = ["אקמצא", "ובר", "קמצא", "חרוב", "ירושלים"]) ∧
    (destroyedFor true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.KamtzaAndBarKamtza
