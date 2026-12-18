import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 64b:7. Two meals for each person it serves. Code a weekday meal as one and a Sabbath meal as two. Each chooses the day he holds to be the smaller meal. -/
namespace Talmud.TwoMealsWeekdayOrSabbath
open Catalog

def words : List String := ["גמ׳", "מני", "מתניתין", "לא", "רבי", "יוחנן", "בן", "ברוקא", "ולא", "ר\"ש", "דתנן", "וכמה", "שיעורו", "מזון", "שתי", "סעודות", "לכל", "אחד", "ואחד", "מזונו", "לחול", "ולא", "לשבת", "דברי", "ר\"מ", "רבי", "יהודה", "אומר", "לשבת", "ולא", "לחול", "וזה", "וזה", "מתכוונין", "להקל"]

abbrev basis (p : Person) : Nat := if p = «rabbi-meir» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["דברי", "ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 4 = ["רבי", "יהודה", "אומר", "לשבת"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 4).take 4 = ["רבי", "יוחנן", "בן", "ברוקא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (m n : Nat) :
    (participant «rabbi-yohanan-b-berokah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["מזון", "שתי", "סעודות", "לכל", "אחד", "ואחד"]) ∧
    (m = 2 * n → n ≤ m ∧ m - n = n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (participant «rabbi-yohanan-b-berokah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 7 = ["לשבת", "ולא", "לחול", "וזה", "וזה", "מתכוונין", "להקל"]) ∧
    (basis «rabbi-meir» = 1 ∧ basis «rabbi-yehudah-b-ilai» = 2 ∧ basis «rabbi-meir» ≠ basis «rabbi-yehudah-b-ilai»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoMealsWeekdayOrSabbath
