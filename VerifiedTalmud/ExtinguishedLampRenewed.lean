import VerifiedTalmud.Catalog
/-! 88b:5. The flag says the flame went out during the night; the number is the oil left in the lamp. Rabbi Yoḥanan in the name of Rabbi (Yehuda HaNasi): once the flame went out the oil and wick count as ashes, so they are replaced even though oil remains. He clears out the ashes, puts in new oil and kindles it: three acts, and none for a lamp that still burns. -/
namespace Talmud.ExtinguishedLampRenewed
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "אמר", "רבי", "נר", "שכבתה", "נידשן", "השמן", "נידשנה", "הפתילה", "כיצד", "עושה", "מטיבה", "ונותן", "בה", "שמן", "ומדליקה"]

abbrev mustRenew (wentOut : Bool) (oilLeft : Nat) : Bool := wentOut || oilLeft == 0
abbrev acts (wentOut : Bool) : Nat := if wentOut then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabi» then decide ((words.drop 3).take 3 = ["אמר", "רבי", "נר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 6 = ["נר", "שכבתה", "נידשן", "השמן", "נידשנה", "הפתילה"]) ∧
    (mustRenew true n = true ∧ mustRenew false 5 = false) := by
  refine ⟨by decide, ?_⟩
  simp [mustRenew]

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 5 = ["מטיבה", "ונותן", "בה", "שמן", "ומדליקה"]) ∧
    (acts true = 3 ∧ acts false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtinguishedLampRenewed
