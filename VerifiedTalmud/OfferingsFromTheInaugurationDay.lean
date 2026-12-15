import VerifiedTalmud.Catalog
/-! 4b:20. In the alternate report Reish Lakish reads the date exclusively. Compare this with the inclusive reading on a discrete calendar. The answer includes that day and every later day. This describes temporal eligibility. -/
namespace Talmud.OfferingsFromTheInaugurationDay
open Catalog

def words : List String := ["איכא", "דאמרי", "איתיביה", "ריש", "לקיש", "לר'", "יוחנן", "אותו", "היום", "שהוקם", "המשכן", "קרבו", "להם", "ישראל", "נדרים", "ונדבות", "חטאות", "ואשמות", "בכורות", "ומעשרות", "אותו", "היום", "אין", "מיכן", "ואילך", "לא", "אימא", "מאותו", "היום", "ואילך"]

abbrev offeredOn (onward : Bool) (start day : Nat) : Prop := if onward then start ≤ day else start = day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase (s d : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["איכא", "דאמרי", "איתיביה", "ריש", "לקיש", "לר'", "יוחנן"] ∧
     (words.drop 20).take 6 = ["אותו", "היום", "אין", "מיכן", "ואילך", "לא"]) ∧
    (offeredOn true s d ∧ ¬ offeredOn false s d ↔ s < d) := by
  refine ⟨by decide, ?_⟩
  simp [offeredOn]; omega

theorem consequence (s : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 4 = ["אימא", "מאותו", "היום", "ואילך"]) ∧
    (∀ d ≥ s, offeredOn true s d) := by
  refine ⟨by decide, ?_⟩
  simp [offeredOn]

end Talmud.OfferingsFromTheInaugurationDay
