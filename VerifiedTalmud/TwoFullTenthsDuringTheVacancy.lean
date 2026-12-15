import VerifiedTalmud.Catalog
/-! 52a:18. Assume the high priest has died and no successor serves on any counted day. Each service uses a full tenth of an ephah. Compare full services with a single daily tenth split into halves, in units of tenths. -/
namespace Talmud.TwoFullTenthsDuringTheVacancy
open Catalog

def words : List String := ["מאי", "הוי", "עלה", "אמר", "ר\"נ", "בר", "יצחק", "ת\"ש", "דתניא", "שלימה", "שחרית", "ושלימה", "בין", "הערבים"]

abbrev dailyTenths (days : Nat) := days + days

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 4).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 4 = ["אמר", "ר\"נ", "בר", "יצחק"] ∧
     (words.drop 9).take 5 = ["שלימה", "שחרית", "ושלימה", "בין", "הערבים"]) ∧
    (dailyTenths d = 2*d) := by
  refine ⟨by decide, ?_⟩
  unfold dailyTenths; omega

theorem consequence (d : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 9).take 5 = ["שלימה", "שחרית", "ושלימה", "בין", "הערבים"]) ∧
    (dailyTenths d - d = d) := by
  refine ⟨by decide, ?_⟩
  unfold dailyTenths; omega

end Talmud.TwoFullTenthsDuringTheVacancy
