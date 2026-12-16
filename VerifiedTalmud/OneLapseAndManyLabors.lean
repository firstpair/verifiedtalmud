import VerifiedTalmud.Catalog
/-! 70b:1. Count distinct primary categories, grouping derivatives with their primary category in this single lapse. Forgetting Shabbat groups the known labors together. Shmuel disputes deriving this contrast from these words. -/
namespace Talmud.OneLapseAndManyLabors
open Catalog

def words : List String := ["שם", "משמעון", "הנה", "אבות", "מהנה", "תולדות", "אחת", "שהיא", "הנה", "זדון", "שבת", "ושגגת", "מלאכות", "הנה", "שהיא", "אחת", "שגגת", "שבת", "וזדון", "מלאכות", "ושמואל", "אחת", "שהיא", "הנה", "והנה", "שהיא", "אחת", "לא", "משמע", "ליה:"]

abbrev offerings256 (knowsDay : Bool) (kinds : Nat) := if knowsDay then kinds else min 1 kinds

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["ושמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 7 = ["אחת", "שהיא", "הנה", "זדון", "שבת", "ושגגת", "מלאכות"]) ∧
    (offerings256 true n = n) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 7 = ["הנה", "שהיא", "אחת", "שגגת", "שבת", "וזדון", "מלאכות"] ∧
     (words.drop 20).take 10 = ["ושמואל", "אחת", "שהיא", "הנה", "והנה", "שהיא", "אחת", "לא", "משמע", "ליה:"]) ∧
    (offerings256 false n < offerings256 true n ↔ 1 < n) := by
  refine ⟨by decide, ?_⟩
  simp [offerings256] <;> omega

end Talmud.OneLapseAndManyLabors
