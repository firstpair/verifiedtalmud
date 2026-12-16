import VerifiedTalmud.Catalog
/-! 6a:2. The preceding clause introduces Rabbi Yehuda HaNasi’s position. In this example participation in warning indicates joining as witnesses. In the example the brothers who merely saw the event did not join as witnesses. The test isolates this ground of disqualification. -/
namespace Talmud.TwoBrothersWhoHappenToSee
open Catalog

def words : List String := ["ואימתי", "בזמן", "שהתרו", "בהן", "אבל", "בזמן", "שלא", "התרו", "בהן", "מה", "יעשו", "שני", "אחין", "שראו", "באחד", "שהרג", "את", "הנפש:"]

abbrev invalid685 (related joined : Bool) := related && joined

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ואימתי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 3 = ["בזמן", "שהתרו", "בהן"]) ∧
    (invalid685 r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 9 = ["אבל", "בזמן", "שלא", "התרו", "בהן", "מה", "יעשו", "שני", "אחין"]) ∧
    (invalid685 true j = true ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TwoBrothersWhoHappenToSee
