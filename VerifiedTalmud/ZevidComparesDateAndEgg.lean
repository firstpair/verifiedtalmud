import VerifiedTalmud.Catalog
/-! 79b:5. Use a common unit for the two volumes. If a large date is smaller, every amount reaching the egg threshold also reaches the date threshold. The amount of one large date supplies a counterexample under Zevid’s strict comparison. No absolute volumes are assumed. -/
namespace Talmud.ZevidComparesDateAndEgg
open Catalog

def words : List String := ["רב", "זביד", "אמר", "כותבת", "הגסה", "שאמרו", "חסרה", "מכביצה", "דתנן", "בית", "שמאי", "אומרים", "שאור", "בכזית", "חמץ", "בככותבת"]

abbrev reaches (amount threshold : Nat) := threshold ≤ amount

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 2 = ["רב", "זביד"]) else
  false

theorem textualCase (d e n : Nat) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 3).take 5 = ["כותבת", "הגסה", "שאמרו", "חסרה", "מכביצה"]) ∧
    (d < e → reaches n e → reaches n d) := by
  refine ⟨by decide, ?_⟩
  unfold reaches; omega

theorem consequence (d e : Nat) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 14).take 2 = ["חמץ", "בככותבת"]) ∧
    (d < e → reaches d d ∧ ¬ reaches d e) := by
  refine ⟨by decide, ?_⟩
  unfold reaches; omega

end Talmud.ZevidComparesDateAndEgg
