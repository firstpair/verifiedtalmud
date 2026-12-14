import VerifiedTalmud.Catalog
/-! 96a:7–9. The first flag marks seizing for sustenance, the second seizing for her marriage settlement. Rav Dimi reports a similar case of Rabbi Shabbetai’s daughter-in-law; Rabbi Shabbetai is left unnamed because the only similar entry is the Jerusalem Talmud spelling רבי שובתיי. Only what she seized for sustenance stays with her; what she seized for her marriage settlement is taken back. -/
namespace Talmud.WidowWhoSeizedMovables
open Catalog

def paragraph7 : List String := ["אמר", "רבי", "אלעזר", "אלמנה", "שתפסה", "מטלטלין", "במזונותיה", "מה", "שתפסה", "תפסה", "תניא", "נמי", "הכי", "אלמנה", "שתפסה", "מטלטלין", "במזונותיה", "מה", "שתפסה", "תפסה"]
def paragraph8 : List String := ["וכן", "כי", "אתא", "רב", "דימי", "אמר", "מעשה", "בכלתו", "של", "ר'", "שבתי", "שתפסה", "דסקיא", "מלאה", "מעות", "ולא", "היה", "כח", "ביד", "חכמים", "להוציא", "מידה"]
def paragraph9 : List String := ["אמר", "רבינא", "ולא", "אמרן", "אלא", "למזוני", "אבל", "לכתובה", "מפקינן", "מינה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev keeps (forSustenance forKetuba : Bool) : Bool := forSustenance && !forKetuba

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 3 = ["רבי", "אלעזר", "אלמנה"]) else
  if p = «rav-dimi» then decide ((words.drop 23).take 2 = ["רב", "דימי"]) else
  if p = «ravina-(i)» then decide ((words.drop 42).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 7).take 3 = ["מה", "שתפסה", "תפסה"]) ∧
    (keeps true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 44).take 8 = ["ולא", "אמרן", "אלא", "למזוני", "אבל", "לכתובה", "מפקינן", "מינה"]) ∧
    (keeps true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WidowWhoSeizedMovables
