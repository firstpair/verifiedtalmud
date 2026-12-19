import VerifiedTalmud.Catalog
/-! 49a:3. Compare natural dampness alone with dampness from either source. Externally moistened but otherwise dry packing distinguishes them. The passage supplies a naturally damp wool sample. Both classifications then include it. Rabbi Oshaya’s garment baraita in the next line receives the same answer. -/
namespace Talmud.MoistureFromTheFleece
open Catalog

def words : List String := ["ת\"ש", "לא", "בתבן", "ולא", "בזגים", "ולא", "במוכין", "ולא", "בעשבים", "בזמן", "שהן", "לחין", "אי", "אמרת", "בשלמא", "לחין", "מחמת", "דבר", "אחר", "שפיר", "אלא", "אי", "אמרת", "לחין", "מחמת", "עצמן", "מוכין", "לחין", "מחמת", "עצמן", "היכי", "משכחת", "לה", "ממרטא", "דביני", "אטמי"]

def context49ap4 : List String := ["והא", "דתני", "רבי", "אושעיא", "טומנין", "בכסות", "יבשה", "ובפירות", "יבשין", "אבל", "לא", "בכסות", "לחה", "ולא", "בפירות", "לחין", "כסות", "לחה", "מחמת", "עצמה", "היכי", "משכחת", "לה", "ממרטא", "דביני", "אטמי:"]
def damp (naturalOnly inherent added : Bool) :=
  inherent || (!naturalOnly && added)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((context49ap4.drop 2).take 2 = ["רבי", "אושעיא"]) else
  false

theorem textualCase (own wet : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 15).take 5 = ["לחין", "מחמת", "דבר", "אחר", "שפיר"] ∧
     (words.drop 26).take 7 = ["מוכין", "לחין", "מחמת", "עצמן", "היכי", "משכחת", "לה"]) ∧
    (damp true own wet ≠ damp false own wet ↔ own = false ∧ wet = true) := by
  refine ⟨by decide, ?_⟩
  cases own <;> cases wet <;> decide

theorem consequence (strict added : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 33).take 3 = ["ממרטא", "דביני", "אטמי"]) ∧
    (damp strict true added = true) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> cases added <;> decide

end Talmud.MoistureFromTheFleece
