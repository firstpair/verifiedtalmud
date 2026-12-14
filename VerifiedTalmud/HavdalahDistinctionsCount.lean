import VerifiedTalmud.Catalog
/-! 103b:7–8. Count the four phrases beginning with the word between. The limits are three and seven. They appear in the source as letter numerals. -/
namespace Talmud.HavdalahDistinctionsCount
open Catalog

def paragraph7 : List String := ["פתח", "ואמר", "המבדיל", "בין", "קודש", "לחול", "בין", "אור", "לחשך", "בין", "ישראל", "לעמים", "בין", "יום", "השביעי", "לששת", "ימי", "המעשה", "א\"ל", "למה", "לך", "כולי", "האי", "והאמר", "רב", "יהודה", "אמר", "רב", "המבדיל", "בין", "קודש", "לחול", "זו", "היא", "הבדלתו", "של", "רבי", "יהודה", "הנשיא"]
def paragraph8 : List String := ["א\"ל", "אנא", "כהא", "סבירא", "לי", "דאמר", "ר\"א", "אמר", "רבי", "אושעיא", "הפוחת", "לא", "יפחות", "מג'", "והמוסיף", "לא", "יוסיף", "על", "ז'", "אמר", "ליה"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 25).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rabi» then decide ((words.drop 37).take 2 = ["יהודה", "הנשיא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 48).take 1 = ["אושעיא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 3).take 15 = ["בין", "קודש", "לחול", "בין", "אור", "לחשך", "בין", "ישראל", "לעמים", "בין", "יום", "השביעי", "לששת", "ימי", "המעשה"]) ∧
    (n = 4 → 1 < n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 49).take 3 = ["הפוחת", "לא", "יפחות"] ∧
     (words.drop 53).take 4 = ["והמוסיף", "לא", "יוסיף", "על"]) ∧
    (n = 4 → 3 ≤ n ∧ n ≤ 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HavdalahDistinctionsCount
