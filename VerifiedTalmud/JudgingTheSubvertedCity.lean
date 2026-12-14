import VerifiedTalmud.Catalog
/-! 112a:4–5. It delays the verdict of those already convicted. Ulla has each one judged and stoned in turn, and Rabbi Yoḥanan says the same. One court cannot hear several accused at once. With as many courts as accused, all are heard together. The author of this view is given only by an abbreviation and is not named here. -/
namespace Talmud.JudgingTheSubvertedCity
open Catalog

def paragraph4 : List String := ["עד", "שיודח", "רובה:", "היכי", "עבדינן", "אמר", "רב", "יהודה", "דנין", "וחובשין", "דנין", "וחובשין", "א\"ל", "עולא", "נמצא", "אתה", "מענה", "את", "דינן", "של", "אלו", "אלא", "אמר", "עולא", "דנין", "וסוקלין", "דנין", "וסוקלין"]
def paragraph5 : List String := ["איתמר", "רבי", "יוחנן", "אמר", "דנין", "וסוקלין", "דנין", "וסוקלין", "ור\"ל", "אמר", "מרבין", "להן", "בתי", "דינין"]

def words : List String := paragraph4 ++ paragraph5
abbrev delaysVerdict (imprisonsFirst executesAtOnce : Bool) := imprisonsFirst && !executesAtOnce
abbrev allAtOnce (courts accused : Nat) : Prop := accused ≤ courts

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 5 = ["אמר", "רב", "יהודה", "דנין", "וחובשין"]) else
  if p = «ulla» then decide ((words.drop 22).take 3 = ["אמר", "עולא", "דנין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 4 = ["רבי", "יוחנן", "אמר", "דנין"]) else
  false

theorem textualCase (i e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 7 = ["נמצא", "אתה", "מענה", "את", "דינן", "של", "אלו"]) ∧
    (delaysVerdict i e = true ↔ i = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 4 = ["מרבין", "להן", "בתי", "דינין"]) ∧
    (¬ allAtOnce 1 (n + 2) ∧ allAtOnce (n + 2) (n + 2)) := by
  refine ⟨by decide, ?_⟩
  unfold allAtOnce
  omega

end Talmud.JudgingTheSubvertedCity
