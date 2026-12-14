import VerifiedTalmud.Catalog
/-! 4a:2. Let n be the number of permitted openings present. Rabbi Yehoshua requires one hundred. The bottoms are permitted in either case and are not counted. -/
namespace Talmud.HundredMouths
open Catalog

def words : List String := ["רבי", "יהושע", "אומר", "אם", "יש", "שם", "מאה", "פומין", "יעלו", "ואם", "לאו", "הפומין", "אסורין", "והשולים", "מותרין"]

def annulled (n : Nat) := 100 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 1 = ["יהושע"]) else
  false

theorem textualCase (n k : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 6 = ["אם", "יש", "שם", "מאה", "פומין", "יעלו"]) ∧
    (¬ annulled n → (annulled (n + k) ↔ 100 - n ≤ k)) := by
  refine ⟨by decide, ?_⟩
  unfold annulled
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 6 = ["ואם", "לאו", "הפומין", "אסורין", "והשולים", "מותרין"]) ∧
    (n + 1 = 100 → ¬ annulled n ∧ annulled (n + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold annulled
  omega

end Talmud.HundredMouths
