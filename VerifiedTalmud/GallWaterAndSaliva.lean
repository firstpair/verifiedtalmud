import VerifiedTalmud.Catalog
/-! 19a:14–16. The first flag marks parchment processed with gall, the second names written in gall water. Gall water does not take on parchment already processed with gall, so the tracing works only on unprocessed parchment. The first flag marks a bill of divorce, the second another document. It is only for bills of divorce, not for other documents. Rav Pappa is the Amora. -/
namespace Talmud.GallWaterAndSaliva
open Catalog

def paragraph14 : List String := ["רבי", "אבהו", "אמר", "במי", "מילין", "והתני", "רבי", "חנינא", "כתבו", "במי", "טריא", "ואפצא", "כשר"]
def paragraph15 : List String := ["ל\"ק", "הא", "דאפיץ", "הא", "דלא", "אפיץ", "שאין", "מי", "מילין", "ע\"ג", "מי", "מילין"]
def paragraph16 : List String := ["רב", "פפא", "אמר", "ברוק", "וכן", "אורי", "ליה", "רב", "פפא", "לפפא", "תוראה", "ברוק", "וה\"מ", "בגיטין", "אבל", "בשטרות", "לא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev validTracing (processedWithGall : Bool) (gallWater : Bool) : Bool := !(processedWithGall && gallWater)
abbrev salivaAllowed (bill : Bool) (otherDocument : Bool) : Bool := bill && !otherDocument

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רבי", "אבהו"]) else
  if p = «rav-pappa» then decide ((words.drop 25).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["רבי", "אבהו", "אמר", "במי", "מילין"]) ∧
    (validTracing true true = false ∧ validTracing false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 37).take 5 = ["וה\"מ", "בגיטין", "אבל", "בשטרות", "לא"]) ∧
    (salivaAllowed true false = true ∧ salivaAllowed b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GallWaterAndSaliva
