import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 98a:16. Count the bandages awaiting retying at the busiest instant. Model successive handling as at most one pending item. With one bandage plus n others, measure potential delay by unfinished items alone. This models readiness in the narrative. -/
namespace Talmud.ReadinessAtTheCityGate
open Catalog

def words : List String := ["אמר", "ליה", "אימת", "אתי", "משיח", "אמר", "ליה", "זיל", "שייליה", "לדידיה", "והיכא", "יתיב", "אפיתחא", "דקרתא", "ומאי", "סימניה", "יתיב", "ביני", "עניי", "סובלי", "חלאים", "וכולן", "שרו", "ואסירי", "בחד", "זימנא", "איהו", "שרי", "חד", "ואסיר", "חד", "אמר", "דילמא", "מבעינא", "דלא", "איעכב"]

abbrev simultaneous (n : Nat) := n
abbrev successive (n : Nat) := min n 1

def inPassage (p : Person) : Bool :=
  if p = «messiah-of-sanhedrin» then decide ((words.drop 4).take 1 = ["משיח"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «messiah-of-sanhedrin» = true ∧
     (words.drop 21).take 10 = ["וכולן", "שרו", "ואסירי", "בחד", "זימנא", "איהו", "שרי", "חד", "ואסיר", "חד"]) ∧
    (successive n < simultaneous n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold successive simultaneous
  omega

theorem consequence (n : Nat) :
    (inPassage «messiah-of-sanhedrin» = true ∧
     (words.drop 32).take 4 = ["דילמא", "מבעינא", "דלא", "איעכב"]) ∧
    (simultaneous (n+1) - successive (n+1) = n) := by
  refine ⟨by decide, ?_⟩
  unfold simultaneous successive
  omega

end Talmud.ReadinessAtTheCityGate
