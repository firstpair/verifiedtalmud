import VerifiedTalmud.Catalog
/-! 22a:1–3. True records ritual impurity. Put the woman’s status first and the blood’s status second in the tissue case. Assign true to Rabbi Eliezer’s premise about the source and false to that of the Sages. -/
namespace Talmud.SeparatingTheWomanAndTheBlood
open Catalog

def paragraph1 : List String := ["כי", "פליגי", "בחתיכה", "מר", "סבר", "דרכה", "של", "אשה", "לראות", "דם", "בחתיכה", "ומר", "סבר", "אין", "דרכה", "של", "אשה", "לראות", "דם", "בחתיכה"]
def paragraph2 : List String := ["רבא", "אמר", "דכולי", "עלמא", "אין", "דרכה", "של", "אשה", "לראות", "דם", "בחתיכה"]
def paragraph3 : List String := ["והכא", "באשה", "טהורה", "ומקור", "מקומו", "טמא", "קמיפלגי", "דר'", "אליעזר", "סבר", "אשה", "טהורה", "ודם", "טמא", "דהא", "אתי", "דרך", "מקור", "ורבנן", "סברי", "אשה", "טהורה", "ומקור", "מקומו", "טהור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev status (sourceImpure : Bool) := (false,sourceImpure)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 20).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 38).take 2 = ["דר'", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 11 = ["רבא", "אמר", "דכולי", "עלמא", "אין", "דרכה", "של", "אשה", "לראות", "דם", "בחתיכה"] ∧
     (words.drop 32).take 6 = ["באשה", "טהורה", "ומקור", "מקומו", "טמא", "קמיפלגי"]) ∧
    ((status s).1 = false ∧ (status s).2 = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 41).take 8 = ["אשה", "טהורה", "ודם", "טמא", "דהא", "אתי", "דרך", "מקור"] ∧
     (words.drop 49).take 7 = ["ורבנן", "סברי", "אשה", "טהורה", "ומקור", "מקומו", "טהור"]) ∧
    ((status true).1 = (status false).1 ∧ (status true).2 ≠ (status false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeparatingTheWomanAndTheBlood
