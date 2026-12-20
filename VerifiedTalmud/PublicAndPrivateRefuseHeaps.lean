import VerifiedTalmud.Catalog
/-! 99b:20. In the incident transmitted by Ravin bar Rav Adda from Rabbi Yitzḥak an individual owner may remove the heap. Here public control removes that particular risk. Treat the sea separately. For the incident before Rabbi Yehuda HaNasi use separate grounds. Present partitions prevent a prohibition on the stated basis. Concern about their persistence blocks a permission. -/
namespace Talmud.PublicAndPrivateRefuseHeaps
open Catalog

def words : List String := ["לא", "קשיא", "הא", "דיחיד", "הא", "דרבים:"]
def context99bp17 : List String := ["והא", "רבין", "בר", "רב", "אדא", "אמר", "רבי", "יצחק", "מעשה", "במבוי", "אחד", "שצידו", "אחד", "כלה", "לים", "וצידו", "אחד", "כלה", "לאשפה", "ובא", "מעשה", "לפני", "רבי", "ולא", "אמר", "בו", "לא", "איסור", "ולא", "היתר"]
def context99bp18 : List String := ["היתר", "לא", "אמר", "בו", "דחיישינן", "שמא", "תנטל", "אשפה", "ויעלה", "הים", "שירטון"]
def context99bp19 : List String := ["איסור", "לא", "אמר", "בו", "דהא", "קיימין", "מחיצות"]


def removal (privateOwner canChangeMind : Bool) := privateOwner && canChangeMind
def verdict (stands atRisk : Bool) := (stands && !atRisk,!stands)

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((context99bp17.drop 1).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  if p = «rabbi-yitzhak» then decide ((context99bp17.drop 5).take 3 = ["אמר", "רבי", "יצחק"]) else
  if p = «rabi» then decide ((context99bp17.drop 21).take 2 = ["לפני", "רבי"]) else
  false

theorem ownership (change : Bool) :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (context99bp18.drop 5).take 6 = ["שמא", "תנטל", "אשפה", "ויעלה", "הים", "שירטון"] ∧
     (words.drop 0).take 6 = ["לא", "קשיא", "הא", "דיחיד", "הא", "דרבים:"]) ∧
    (removal true change ≠ removal false change ↔ change = true) := by
  refine ⟨by decide, ?_⟩
  cases change <;> decide

theorem neither (present danger : Bool) :
    (inPassage «rabi» = true ∧
     (context99bp18.drop 5).take 6 = ["שמא", "תנטל", "אשפה", "ויעלה", "הים", "שירטון"] ∧
     (context99bp19.drop 4).take 3 = ["דהא", "קיימין", "מחיצות"] ∧
     (words.drop 2).take 4 = ["הא", "דיחיד", "הא", "דרבים:"]) ∧
    (verdict present danger = (false,false) ↔ present = true ∧ danger = true) := by
  refine ⟨by decide, ?_⟩
  cases present <;> cases danger <;> decide

end Talmud.PublicAndPrivateRefuseHeaps
