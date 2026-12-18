import VerifiedTalmud.Catalog
/-! 106a:15. Rava at 106a:14 cites the case where witnesses precede admission. This tests only necessary conditions for double payment. An oath outside court and a volunteered oath are independent escape routes. Test their union against the additional premise. -/
namespace Talmud.DoublePaymentConstrainsTheOath
open Catalog

def words : List String := ["והכא", "חוץ", "לב\"ד", "וקפץ", "לא", "מצית", "אמרת", "כפל", "קתני"]

def context106ap14 : List String := ["מתיב", "רבא", "בעל", "הבית", "שטען", "טענת", "גנב", "בפקדון", "ונשבע", "והודה", "ובאו", "עדים", "אם", "עד", "שלא", "באו", "עדים", "הודה", "משלם", "קרן", "וחומש", "ואשם", "ואם", "משבאו", "עדים", "הודה", "משלם", "תשלומי", "כפל", "ואשם"]
abbrev possible2038 (court imposed doubleDue : Bool) := !doubleDue || (court && imposed)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context106ap14.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["והכא", "חוץ", "לב\"ד", "וקפץ", "לא", "מצית", "אמרת", "כפל", "קתני"]) ∧
    (possible2038 c i true = true ↔ c = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (c i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["לא", "מצית", "אמרת", "כפל", "קתני"]) ∧
    (possible2038 c i false ≠ possible2038 c i true ↔ c = false ∨ i = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

end Talmud.DoublePaymentConstrainsTheOath
