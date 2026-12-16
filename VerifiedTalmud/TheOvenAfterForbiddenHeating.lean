import VerifiedTalmud.Catalog
/-! 2:1:11. The opening mishna prohibits using the leaven as fuel after its time. None means no breach of this kind to remedy. Read the introduced comparison as assigning distinct remedies after the transgression. -/
namespace Talmud.TheOvenAfterForbiddenHeating
open Catalog

def words : List String := ["לֹא", "יַסִּיק", "בּוֹ", "תַּנּוּר", "וְכִירַיִם.", "עָבַר", "וְהִסִּיק.", "יָיבֹא", "כְהָדָא.", "אִם", "חָדָשׁ", "יוּתָּץ.", "אִם", "יָשָׁן", "יוּצָּן."]

inductive Remedy1150 where
  | destroy | cool
  deriving DecidableEq
open Remedy1150
def response1150 (used fresh : Bool) : Option Remedy1150 := if used then some (if fresh then destroy else cool) else none

theorem textualCase (u : Bool) :
    ((words.drop 0).take 7 = ["לֹא", "יַסִּיק", "בּוֹ", "תַּנּוּר", "וְכִירַיִם.", "עָבַר", "וְהִסִּיק."] ∧
     (words.drop 9).take 6 = ["אִם", "חָדָשׁ", "יוּתָּץ.", "אִם", "יָשָׁן", "יוּצָּן."]) ∧
    (response1150 u true ≠ response1150 u false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u n : Bool) :
    ((words.drop 5).take 2 = ["עָבַר", "וְהִסִּיק."] ∧
     (words.drop 9).take 6 = ["אִם", "חָדָשׁ", "יוּתָּץ.", "אִם", "יָשָׁן", "יוּצָּן."]) ∧
    (response1150 u n = some cool ↔ u = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases n <;> decide

end Talmud.TheOvenAfterForbiddenHeating
