import VerifiedTalmud.Catalog
/-! 25b:4. The breakdown comes from the Mishnah’s schedule of fasts and is not stated in this story. Number the fasts from zero. -/
namespace Talmud.ThirteenFastsOfEliezer
open Catalog

def words : List String := ["ת\"ר", "מעשה", "ברבי", "אליעזר", "שגזר", "שלש", "עשרה", "תעניות", "על", "הצבור", "ולא", "ירדו", "גשמים", "באחרונה", "התחילו", "הצבור", "לצאת", "אמר", "להם", "תקנתם", "קברים", "לעצמכם", "געו", "כל", "העם", "בבכיה", "וירדו", "גשמים"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["אליעזר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 6 = ["שגזר", "שלש", "עשרה", "תעניות", "על", "הצבור"]) ∧
    (a = 3 → b = 3 → c = 7 → a + b + c = 13) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n l : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 4 = ["ולא", "ירדו", "גשמים", "באחרונה"]) ∧
    (n = 13 → l + 1 = n → l = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirteenFastsOfEliezer
