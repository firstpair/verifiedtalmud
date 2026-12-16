import VerifiedTalmud.Catalog
/-! 33a:24. Model the proposed loss of the current day alone. Earlier days stay credited. This is one branch of Rami’s dilemma. Compare losing the day with keeping it under the contact alternative continued on 33b. This comparison does not adjudicate the subsequent objections. -/
namespace Talmud.RamiAndTheConditionalLossOfACleanDay
open Catalog

def words : List String := ["בעי", "רמי", "בר", "חמא", "פולטת", "שכבת", "זרע", "מהו", "שתסתור", "בזיבה", "רואה", "היתה", "וסותרת"]

abbrev credited133 (emission : Bool) (prior : Nat) := if emission then prior else prior + 1

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"] ∧
     (words.drop 10).take 3 = ["רואה", "היתה", "וסותרת"]) ∧
    (credited133 true n = n ∧ credited133 true n < n + 1) := by
  refine ⟨by decide, ?_⟩
  simp [credited133]

theorem consequence (n : Nat) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 7).take 3 = ["מהו", "שתסתור", "בזיבה"]) ∧
    (n < 7 → (credited133 false n ≥ 7 ∧ credited133 true n < 7 ↔ n = 6)) := by
  refine ⟨by decide, ?_⟩
  simp [credited133]; omega

end Talmud.RamiAndTheConditionalLossOfACleanDay
