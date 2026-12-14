import VerifiedTalmud.Catalog
/-! 73a:14–15. The flags record a nazirite’s and a leper’s guilt offering. The leper’s is explicit; the verse adds the nazirite’s. The verse “yours it is” makes it his property, so he may even betroth a woman with it. The flags record priestly property and that it is the convert’s theft. -/
namespace Talmud.GuiltOfferingOfANazirite
open Catalog

def paragraph14 : List String := ["אלא", "לרבות", "אשם", "נזיר", "כאשם", "מצורע", "סלקא", "דעתך", "אמינא", "להכשיר", "קא", "אתי", "קמ\"ל"]
def paragraph15 : List String := ["(במדבר", "יח,", "ט)", "אשר", "ישיבו", "זה", "גזל", "הגר", "(במדבר", "יח,", "ט)", "לך", "היא", "ולבניך", "שלך", "היא", "ולבניך", "אפילו", "לקדש", "בו", "את", "האשה"]

def words : List String := paragraph14 ++ paragraph15
abbrev priestsShare (nazir metzora : Bool) := nazir || metzora
abbrev mayBetrothWith (priestsProperty gezelHaGer : Bool) := priestsProperty || gezelHaGer

theorem textualCase (m : Bool) :
    ((words.drop 0).take 6 = ["אלא", "לרבות", "אשם", "נזיר", "כאשם", "מצורע"]) ∧
    (priestsShare true m = true ∧ priestsShare false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    ((words.drop 30).take 5 = ["אפילו", "לקדש", "בו", "את", "האשה"]) ∧
    (mayBetrothWith p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GuiltOfferingOfANazirite
