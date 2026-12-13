import VerifiedTalmud.Catalog
/-! 38a:10. Within Rabbi Eliezer’s comparison of renewed presence and relying on the first deposit, neither route is available exactly when the food is gone and the person has not renewed his presence. The ability to renew by presence matters to this comparison exactly when the old food cannot serve. Availability here leaves all other requirements fixed. -/
namespace Talmud.EliezerAndRenewingAnEruv
open Catalog

def words : List String := ["אמר", "להן", "ר\"א", "אי", "אתם", "מודים", "שאם", "עירב", "ברגליו", "ביום", "ראשון", "מערב", "ברגליו", "ביום", "שני", "נאכל", "עירובו", "ביום", "ראשון", "אין", "יוצא", "עליו", "ביום", "שני"]

def available (newPresence consumed : Bool) := newPresence || !consumed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 1 = ["ר\"א"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 8 = ["עירב", "ברגליו", "ביום", "ראשון", "מערב", "ברגליו", "ביום", "שני"] ∧
     (words.drop 15).take 9 = ["נאכל", "עירובו", "ביום", "ראשון", "אין", "יוצא", "עליו", "ביום", "שני"]) ∧
    (available p c = false ↔ p = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 5 = ["אין", "יוצא", "עליו", "ביום", "שני"]) ∧
    (available true c ≠ available false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EliezerAndRenewingAnEruv
