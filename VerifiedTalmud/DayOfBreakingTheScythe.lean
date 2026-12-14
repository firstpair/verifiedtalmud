import VerifiedTalmud.Catalog
/-! 31a:4. The first flag marks the time after the fifteenth of Av, the second cutting wood for the altar. The day was called the breaking of the scythe because cutting stopped then. Rav Menashya, who says this, has no catalog entry and is not linked. The first flag marks the season after the fifteenth of Av, when nights lengthen, the second adding nightly study. One who adds will add; one who does not, Rav Yosef explains, his mother will bury him. -/
namespace Talmud.DayOfBreakingTheScythe
open Catalog

def words : List String := ["אמר", "רב", "מנשיא", "וקרו", "ליה", "יום", "תבר", "מגל", "מכאן", "ואילך", "דמוסיף", "יוסיף", "ודלא", "מוסיף", "(יאסף)", "(תני", "רב", "יוסף)", "מאי", "יאסף", "אמר", "רב", "יוסף", "תקבריה", "אימיה:"]

abbrev cuttingWood (afterAv15 forAltar : Bool) := forAltar && !afterAv15
abbrev addsLife (afterAv15 addsStudy : Bool) := afterAv15 && addsStudy

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (f a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 5 = ["וקרו", "ליה", "יום", "תבר", "מגל"]) ∧
    (cuttingWood true f = false ∧ cuttingWood false true = true ∧ cuttingWood a false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 4 = ["מכאן", "ואילך", "דמוסיף", "יוסיף"]) ∧
    (addsLife true true = true ∧ addsLife true false = false ∧ addsLife false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DayOfBreakingTheScythe
