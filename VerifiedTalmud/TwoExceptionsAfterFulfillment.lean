import VerifiedTalmud.Catalog
/-! 60a:1. Against a general end to misuse after the rite is completed, count removal of ashes as one exceptional text. The garment passage supplies the second under the reading requiring storage. Rabbi Dosa permits reuse of these vestments by an ordinary priest. This removes one member from the specified pair. It does not rule out finding a different second text. -/
namespace Talmud.TwoExceptionsAfterFulfillment
open Catalog

def words : List String := ["משום", "דהוי", "תרומת", "הדשן", "ובגדי", "כהונה", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]

def context60ap3 : List String := ["אלא", "לרבי", "דוסא", "דאמר", "בגדי", "כהונה", "ראוין", "הן", "לכהן", "הדיוט", "מאי", "איכא", "למימר"]
def context59bp4 : List String := ["ואימא", "לאחר", "כפרה", "כלפני", "כפרה", "מה", "לפני", "כפרה", "יש", "בו", "מעילה", "אף", "לאחר", "כפרה", "יש", "בו", "מעילה", "אין", "לך", "דבר", "שנעשית", "מצותו", "ומועלין", "בו", "ולא", "והרי", "תרומת", "הדשן"]
def context60ap2 : List String := ["הניחא", "לרבנן", "דאמרי", "והניחם", "שם", "מלמד", "שטעונין", "גניזה"]
def duplicate (ash garment : Bool) := ash && garment
def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((context60ap3.drop 1).take 2 = ["לרבי", "דוסא"]) else
  false

theorem textualCase (g : Bool) :
    ((words.drop 2).take 8 = ["תרומת", "הדשן", "ובגדי", "כהונה", "שני", "כתובין", "הבאין", "כאחד"]) ∧
    (((context59bp4.drop 17).take 7 = ["אין", "לך", "דבר", "שנעשית", "מצותו", "ומועלין", "בו"] ∧ (context60ap2.drop 6).take 2 = ["שטעונין", "גניזה"]) ∧ (duplicate true g = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 10).take 7 = ["וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]) ∧
    (((context59bp4.drop 17).take 7 = ["אין", "לך", "דבר", "שנעשית", "מצותו", "ומועלין", "בו"] ∧ (context60ap3.drop 4).take 6 = ["בגדי", "כהונה", "ראוין", "הן", "לכהן", "הדיוט"]) ∧ (duplicate true true = true ∧ duplicate true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoExceptionsAfterFulfillment
