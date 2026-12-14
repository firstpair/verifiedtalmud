import VerifiedTalmud.Catalog
/-! 85b:10. The flags record sun and rain. Rabbi Shmuel bar Rav Yitzḥak gives the shelter of lepers as the reason the gates were not sanctified. Either condition suffices in the stated reason. -/
namespace Talmud.GateShelterForLepers
open Catalog

def words : List String := ["דאמר", "רבי", "שמואל", "בר", "רב", "יצחק", "מפני", "מה", "לא", "נתקדשו", "שערי", "ירושלים", "מפני", "שמצורעין", "מגינין", "תחתיהן", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים"]

abbrev shelter (sun rain : Bool) := sun || rain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 2).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 16).take 6 = ["בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים"]) ∧
    (shelter s r = false ↔ s = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 6).take 6 = ["מפני", "מה", "לא", "נתקדשו", "שערי", "ירושלים"]) ∧
    (shelter s r = true ↔ s = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.GateShelterForLepers
