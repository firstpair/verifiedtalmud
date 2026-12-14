import VerifiedTalmud.Catalog
/-! 17b:11. The paragraph ties the ruling to a view cited by an abbreviation, which this module does not identify. A true flag means that view is followed. Only the dependence stated in the paragraph is modeled. -/
namespace Talmud.ShmuelOffspringOffered
open Catalog

def words : List String := ["למאי", "הלכתא", "אמר", "שמואל", "ליקרב", "ואליבא", "דר\"א"]

abbrev offered (followsView : Bool) := followsView

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 3 = ["אמר", "שמואל", "ליקרב"]) ∧
    (offered v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["למאי", "הלכתא"]) ∧
    (offered a = offered b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShmuelOffspringOffered
