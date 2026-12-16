import VerifiedTalmud.Catalog
/-! 30a:1. Rabbi Yoḥanan identifies the three readings on 29b. Use dates in Av, including the ninth for Rabbi Meir. Rabbi Yehuda adds the remaining dates of the month. Rabban Shimon ben Gamliel selects the week containing the ninth. Parameterize the beginning of that week. It includes the tenth unless the ninth is the last day of the week. -/
namespace Talmud.ThreeReadingsOfTheMourningPeriod
open Catalog

def words : List String := ["מחגה", "ומ\"ד", "כל", "החדש", "כולו", "אסור", "מחדשה", "ומ\"ד", "כל", "השבת", "כולה", "אסור", "משבתה"]

abbrev month932 (d : Nat) := 1 ≤ d ∧ d ≤ 30
abbrev until932 (d : Nat) := 1 ≤ d ∧ d ≤ 9
abbrev week932 (start d : Nat) := start ≤ d ∧ d < start + 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["מחגה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 4 = ["כל", "החדש", "כולו", "אסור"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 4 = ["כל", "השבת", "כולה", "אסור"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 7 = ["מחגה", "ומ\"ד", "כל", "החדש", "כולו", "אסור", "מחדשה"]) ∧
    (month932 d ∧ ¬ until932 d ↔ 10 ≤ d ∧ d ≤ 30) := by
  refine ⟨by decide, ?_⟩
  unfold month932 until932
  omega

theorem consequence (start : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 6 = ["ומ\"ד", "כל", "השבת", "כולה", "אסור", "משבתה"]) ∧
    (week932 start 9 → (week932 start 10 ↔ 3 < start)) := by
  refine ⟨by decide, ?_⟩
  unfold week932
  omega

end Talmud.ThreeReadingsOfTheMourningPeriod
