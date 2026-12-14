import VerifiedTalmud.Catalog
/-! 123b:8. A true flag marks contact with consecrated items. The statement says nothing beyond them, and the model treats other items as unaffected. Compare two items touched by the same animal. -/
namespace Talmud.SlaughteredTereifaImpurity
open Catalog

def words : List String := ["טרפה", "בת", "טמויי", "היא", "אין", "כדאבוה", "דשמואל", "דאמר", "אבוה", "דשמואל", "טרפה", "ששחטה", "מטמאה", "במוקדשין"]

abbrev defiles (consecrated : Bool) := consecrated

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 8).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 10).take 4 = ["טרפה", "ששחטה", "מטמאה", "במוקדשין"]) ∧
    (defiles c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 0).take 4 = ["טרפה", "בת", "טמויי", "היא"]) ∧
    (defiles a ≠ defiles b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SlaughteredTereifaImpurity
