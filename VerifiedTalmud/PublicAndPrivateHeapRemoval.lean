import VerifiedTalmud.Catalog
/-! 99b:16. The resolution at 99b:20 treats the Mishnah’s heap as public and stable. The possibility of removal in the reported alleyway case concerns a private heap. The incident reported by Ravin bar Rav Adda in Rabbi Yitzḥak’s name concerns a present partition whose future removal is feared. Restrict this test to the heap, leaving the sea aside. -/
namespace Talmud.PublicAndPrivateHeapRemoval
open Catalog

def words : List String := ["אשפה", "ברה\"ר", "וכו':", "ולא", "חיישינן", "שמא", "תנטל", "אשפה"]

def context99bp17 : List String := ["והא", "רבין", "בר", "רב", "אדא", "אמר", "רבי", "יצחק", "מעשה", "במבוי", "אחד", "שצידו", "אחד", "כלה", "לים", "וצידו", "אחד", "כלה", "לאשפה", "ובא", "מעשה", "לפני", "רבי", "ולא", "אמר", "בו", "לא", "איסור", "ולא", "היתר"]
def context99bp20 : List String := ["לא", "קשיא", "הא", "דיחיד", "הא", "דרבים:"]
def atRisk (privateHeap present : Bool) := privateHeap && present
def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((context99bp17.drop 1).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  if p = «rabbi-yitzhak» then decide ((context99bp17.drop 5).take 3 = ["אמר", "רבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 2 = ["אשפה", "ברה\"ר"]) ∧
    (((context99bp20.drop 2).take 4 = ["הא", "דיחיד", "הא", "דרבים:"]) ∧ (atRisk false true = false ∧ atRisk true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (priv : Bool) :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 5 = ["ולא", "חיישינן", "שמא", "תנטל", "אשפה"]) ∧
    (((context99bp20.drop 2).take 4 = ["הא", "דיחיד", "הא", "דרבים:"]) ∧ (atRisk priv true = true ↔ priv = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases priv <;> decide

end Talmud.PublicAndPrivateHeapRemoval
