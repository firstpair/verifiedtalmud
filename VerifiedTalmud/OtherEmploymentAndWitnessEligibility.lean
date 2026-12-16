import VerifiedTalmud.Catalog
/-! 24b:21–22. Under Rabbi Yehuda the occupation test concerns this ground of disqualification alone. Use the continuation on 25a for Yehoshua ben Levi’s reading of when. If shared by the Rabbis, the qualification supplies a counterexample to disqualification from play alone. -/
namespace Talmud.OtherEmploymentAndWitnessEligibility
open Catalog

def paragraph21 : List String := ["(ותנן)", "א\"ר", "יהודה", "אימתי", "בזמן", "שאין", "להן", "אומנות", "אלא", "הוא", "אבל", "יש", "להן", "אומנות", "שלא", "הוא", "(הרי", "זה)", "כשרים", "אלמא", "טעמא", "דמתניתין", "משום", "יישובו", "של", "עולם", "הוא", "קשיא", "לרמי", "בר", "חמא"]
def paragraph22 : List String := ["וכי", "תימא", "פליגי", "רבנן", "עליה", "דר'", "יהודה", "והא\"ר", "יהושע", "בן", "לוי", "כל", "מקום", "שא\"ר", "יהודה"]

def words : List String := paragraph21 ++ paragraph22
abbrev disqualified136 (plays otherWork : Bool) := plays && !otherWork

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rami-b-hama» then decide ((words.drop 28).take 3 = ["לרמי", "בר", "חמא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 38).take 4 = ["והא\"ר", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 4).take 6 = ["בזמן", "שאין", "להן", "אומנות", "אלא", "הוא"] ∧
     (words.drop 10).take 9 = ["אבל", "יש", "להן", "אומנות", "שלא", "הוא", "(הרי", "זה)", "כשרים"]) ∧
    (disqualified136 true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 27).take 4 = ["קשיא", "לרמי", "בר", "חמא"] ∧
     (words.drop 31).take 7 = ["וכי", "תימא", "פליגי", "רבנן", "עליה", "דר'", "יהודה"] ∧
     (words.drop 38).take 4 = ["והא\"ר", "יהושע", "בן", "לוי"]) ∧
    (¬ (∀ w, disqualified136 true w = true) ∧ disqualified136 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OtherEmploymentAndWitnessEligibility
