import VerifiedTalmud.Catalog
/-! 122b:20–21. Rabbi Abbahu in Reish Lakish’s name: up to four mil; farther only if he is paid for it. If a synagogue or water lies within four mil ahead he must go on; not when it is behind or farther. -/
namespace Talmud.FourMilForKneadingAndPrayer
open Catalog

def paragraph20 : List String := ["(רבי", "אבהו", "משום", "דריש", "לקיש", "אמר)", "לגבל"]
def paragraph21 : List String := ["ולתפלה", "ולנטילת", "ידים", "ארבעת", "מילין"]

def words : List String := paragraph20 ++ paragraph21
abbrev mustWalk (mil : Nat) (paid : Bool) : Bool := mil ≤ 4 || paid
abbrev mustGoOn (mil : Nat) (ahead : Bool) : Bool := ahead && mil ≤ 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["(רבי", "אבהו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 1 = ["לגבל"]) ∧
    (mustWalk 4 false = true ∧ mustWalk 5 false = false ∧ mustWalk 9 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 5 = ["ולתפלה", "ולנטילת", "ידים", "ארבעת", "מילין"]) ∧
    (mustGoOn 4 true = true ∧ mustGoOn 5 true = false ∧ mustGoOn 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourMilForKneadingAndPrayer
