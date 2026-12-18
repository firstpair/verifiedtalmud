import VerifiedTalmud.Catalog
import VerifiedTalmud.CountingMonthFestival
import VerifiedTalmud.AWeekAmongTheCountingUnits
/-! 5a:3. The aligned reading has unqualified Rabbi Shimon, indexed here by convention. The Hebrew places ben Elazar in parentheses. Preserve the variant without deciding between identities. The next answer repeats the same verb and time unit for both occasions. Compare the one-day challenge with Rava’s week count in 5a:5. Count the festival as day one. -/
namespace Talmud.WhichCountSetsTheShavuotWindow
open Catalog

def words : List String := ["ות\"ק", "ורבי", "שמעון", "(בן", "אלעזר)", "תשלומין", "לעצרת", "מנא", "להו"]

abbrev limit1410 := Talmud.AWeekAmongTheCountingUnits.withinWindow
abbrev count1410 := Talmud.CountingMonthFestival.words

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 9 = ["ות\"ק", "ורבי", "שמעון", "(בן", "אלעזר)", "תשלומין", "לעצרת", "מנא", "להו"]) ∧
    ((count1410.drop 12).take 2 = ["מנה","ימים"] ∧ (count1410.drop 16).take 2 = ["מנה","ימים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 4 = ["תשלומין", "לעצרת", "מנא", "להו"]) ∧
    ((limit1410 true d ∧ ¬ limit1410 false d) ↔ 2 ≤ d ∧ d ≤ 7) := by
  refine ⟨by decide, ?_⟩
  simp [limit1410,Talmud.AWeekAmongTheCountingUnits.withinWindow,Talmud.AWeekAmongTheCountingUnits.days] <;> omega

end Talmud.WhichCountSetsTheShavuotWindow
