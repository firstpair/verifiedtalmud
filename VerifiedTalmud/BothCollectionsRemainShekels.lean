import VerifiedTalmud.Catalog
/-! 65a:13. Assume a lost collection and the town’s replacement payment. Recovery by finding and recovery by return from thieves have the same effect. Both collections retain their status. Rava explains Rabbi Yehuda by permitting use in the next year. Compare the two positions only on credit for a recovered surplus. -/
namespace Talmud.BothCollectionsRemainShekels
open Catalog

def words : List String := ["נמצאו", "או", "שהחזירום", "הגנבים", "אלו", "ואלו", "שקלים", "הם", "ואין", "עולין", "להן", "לשנה", "הבאה", "ר'", "יהודה", "אומר", "עולין", "להן", "לשנה", "הבאה"]

def context65ap13 : List String := ["נמצאו", "או", "שהחזירום", "הגנבים", "אלו", "ואלו", "שקלים", "הם", "ואין", "עולין", "להן", "לשנה", "הבאה", "ר'", "יהודה", "אומר", "עולין", "להן", "לשנה", "הבאה"]
def context65ap14 : List String := ["מ\"ט", "דר'", "יהודה", "אמר", "רבא", "קסבר", "רבי", "יהודה", "חובות", "של", "שנה", "זו", "קריבות", "לשנה", "הבאה"]
def context65ap12 : List String := ["ואם", "לאו", "נשבעין", "לבני", "העיר", "ובני", "העיר", "שוקלין", "אחרים", "תחתיהן"]
def extraBatch (found returned replaced : Bool) := (found || returned) && replaced
def credit (hasExtra permits : Bool) := hasExtra && permits
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context65ap13.drop 13).take 2 = ["ר'", "יהודה"]) else
  if p = «rava» then decide ((context65ap14.drop 3).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (found returned paid : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["נמצאו", "או", "שהחזירום", "הגנבים", "אלו", "ואלו", "שקלים", "הם"]) ∧
    (((context65ap12.drop 5).take 5 = ["ובני", "העיר", "שוקלין", "אחרים", "תחתיהן"]) ∧ (extraBatch found returned paid = extraBatch returned found paid ∧ (extraBatch found returned paid = true ↔ paid = true ∧ (found = true ∨ returned = true)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases found <;> cases returned <;> cases paid <;> decide

theorem consequence (surplus : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 12 = ["ואין", "עולין", "להן", "לשנה", "הבאה", "ר'", "יהודה", "אומר", "עולין", "להן", "לשנה", "הבאה"]) ∧
    (((context65ap14.drop 8).take 7 = ["חובות", "של", "שנה", "זו", "קריבות", "לשנה", "הבאה"]) ∧ (credit surplus true ≠ credit surplus false ↔ surplus = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases surplus <;> decide

end Talmud.BothCollectionsRemainShekels
