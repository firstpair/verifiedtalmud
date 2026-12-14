import VerifiedTalmud.Catalog
/-! 67b:2. The flags record that the two verses are adjacent and that the neighboring offense is punished by stoning. The derivation rests on adjacency alone. Other derivations in the passage are not modeled. -/
namespace Talmud.SorcererStoningJuxtaposition
open Catalog

def words : List String := ["בן", "עזאי", "אומר", "נאמר", "(שמות", "כב,", "יז)", "מכשפה", "לא", "תחיה", "ונאמר", "(שמות", "כב,", "יח)", "כל", "שוכב", "עם", "בהמה", "מות", "יומת", "סמכו", "ענין", "לו", "מה", "שוכב", "עם", "בהמה", "בסקילה", "אף", "מכשף", "בסקילה"]

abbrev stoned (juxtaposed neighborStoned : Bool) := juxtaposed && neighborStoned

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 0).take 2 = ["בן", "עזאי"]) else
  false

theorem textualCase (j n : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 23).take 8 = ["מה", "שוכב", "עם", "בהמה", "בסקילה", "אף", "מכשף", "בסקילה"]) ∧
    (stoned j n = true ↔ j = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 20).take 3 = ["סמכו", "ענין", "לו"]) ∧
    (stoned false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SorcererStoningJuxtaposition
