import VerifiedTalmud.Catalog
/-! 48a:9–11. The flag selects his baraita; the number counts the lambs. Two are drawn and sprinkled not for their own sake. Rabbi Ḥanina Tirta has no catalog entry. The first flag selects Rabbi Yoḥanan; the second marks a sin committed for the sake of gain. -/
namespace Talmud.FourLambsForTwoLoaves
open Catalog

def paragraph9 : List String := ["תני", "ר'", "חנינא", "טירתא", "קמיה", "דר'", "יוחנן", "שחט", "ארבעה", "כבשים", "על", "ב'", "חלות", "מושך", "שנים", "מהן", "וזורק", "דמן", "שלא", "לשמן"]
def paragraph10 : List String := ["שאם", "אי", "אתה", "אומר", "כך", "הפסדת", "את", "האחרונים"]
def paragraph11 : List String := ["אמר", "לו", "ר'", "יוחנן", "וכי", "אומר", "לו", "לאדם", "עמוד", "וחטא", "בשביל", "שתזכה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev notForItsSake (hanina : Bool) (lambs : Nat) : Nat := if hanina then lambs - 2 else 0
abbrev allowed (yochanan sinForGain : Bool) : Bool := !(yochanan && sinForGain)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 3 = ["שחט", "ארבעה", "כבשים"]) ∧
    (notForItsSake true 4 = 2 ∧ notForItsSake false 4 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 8 = ["וכי", "אומר", "לו", "לאדם", "עמוד", "וחטא", "בשביל", "שתזכה"]) ∧
    (allowed true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FourLambsForTwoLoaves
