import VerifiedTalmud.Catalog
/-! 73a:6. For discovered vows after unspecified marriage, record contract payment first and the inferred divorce requirement second. Fix the unspecified marriage and the inferred divorce requirement. Leave the earlier conditional betrothal as a hypothesis. -/
namespace Talmud.TheProposedChallengeToShmuelFromVows
open Catalog

def words : List String := ["תנן", "כנסה", "סתם", "ונמצאו", "עליה", "נדרים", "תצא", "שלא", "בכתובה", "כתובה", "הוא", "דלא", "בעיא", "הא", "גיטא", "בעיא", "מאי", "לאו", "קידשה", "על", "תנאי", "וכנסה", "סתם", "תיובתא", "דשמואל"]

abbrev inferred (vows : Bool) := (!vows,true)
abbrev challenge (conditionalVow unstatedMarriage getRequired : Bool) := conditionalVow && unstatedMarriage && getRequired

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 8 = ["כנסה", "סתם", "ונמצאו", "עליה", "נדרים", "תצא", "שלא", "בכתובה"] ∧
     (words.drop 13).take 3 = ["הא", "גיטא", "בעיא"]) ∧
    (inferred true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 9 = ["מאי", "לאו", "קידשה", "על", "תנאי", "וכנסה", "סתם", "תיובתא", "דשמואל"]) ∧
    (challenge c true (inferred true).2 = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheProposedChallengeToShmuelFromVows
