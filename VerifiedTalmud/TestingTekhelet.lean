import VerifiedTalmud.Catalog
/-! 42b:15–16. The first flag marks an item that can be tested, the second a scroll or mezuza. Sky-blue wool and phylacteries are bought only from an expert. With three substances (alum, fenugreek water, urine); the Gemara then defends the baraita, so tekhelet is still bought only from an expert. -/
namespace Talmud.TestingTekhelet
open Catalog

def paragraph15 : List String := ["ת\"ר", "תכלת", "אין", "לה", "בדיקה", "ואין", "נקחית", "אלא", "מן", "המומחה", "תפילין", "יש", "להם", "בדיקה", "ואין", "ניקחין", "אלא", "מן", "המומחה", "ספרים", "ומזוזות", "יש", "להן", "בדיקה", "וניקחין", "מכל", "אדם"]
def paragraph16 : List String := ["ותכלת", "אין", "לה", "בדיקה", "והא", "רב", "יצחק", "בריה", "דרב", "יהודה", "בדיק", "ליה", "(סי'", "בגשם)", "מייתי", "מגביא", "גילא", "ומיא", "דשבלילתא", "ומימי", "רגלים"]

def words : List String := paragraph15 ++ paragraph16
abbrev fromAnyone (testable scroll : Bool) := testable && scroll
abbrev ingredients : List String := ["גילא", "שבלילתא", "מימי רגלים"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 32).take 5 = ["רב", "יצחק", "בריה", "דרב", "יהודה"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 19).take 8 = ["ספרים", "ומזוזות", "יש", "להן", "בדיקה", "וניקחין", "מכל", "אדם"]) ∧
    (fromAnyone t s = true ↔ (t = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 41).take 7 = ["מייתי", "מגביא", "גילא", "ומיא", "דשבלילתא", "ומימי", "רגלים"]) ∧
    (ingredients.length = 3 ∧ fromAnyone true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestingTekhelet
