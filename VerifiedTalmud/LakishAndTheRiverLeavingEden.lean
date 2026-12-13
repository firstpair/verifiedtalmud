import VerifiedTalmud.Catalog
/-! 99a:16. If dwelling in the garden entails seeing it and Eden has never been seen, the identity proposal conflicts with the two observations. Treat flowing from a place to irrigate another as a relation. The inference from the verse is valid under the explicit assumption that this relation never holds from a place to itself. -/
namespace Talmud.LakishAndTheRiverLeavingEden
open Catalog

def words : List String := ["מאי", "עין", "לא", "ראתה", "אמר", "רבי", "יהושע", "בן", "לוי", "זה", "יין", "המשומר", "בענביו", "מששת", "ימי", "בראשית", "ר\"ל", "אמר", "זה", "עדן", "לא", "ראתה", "עין", "מעולם", "וא\"ת", "אדם", "היכן", "דר", "בגן", "ואם", "תאמר", "גן", "הוא", "עדן", "תלמוד", "לומר", "(בראשית", "ב,", "י)", "ונהר", "יוצא", "מעדן", "להשקות", "את", "הגן:"]

def consistent (same sawGarden sawEden : Bool) := !same || (sawGarden == sawEden)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 1 = ["ר\"ל"]) else
  if p = «adam» then decide ((words.drop 25).take 1 = ["אדם"]) else
  false

theorem textualCase (same : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «adam» = true ∧
     (words.drop 18).take 6 = ["זה", "עדן", "לא", "ראתה", "עין", "מעולם"] ∧
     (words.drop 25).take 4 = ["אדם", "היכן", "דר", "בגן"] ∧
     (words.drop 31).take 3 = ["גן", "הוא", "עדן"]) ∧
    (consistent same true false = true ↔ same = false) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem consequence (R : Nat → Nat → Prop) (e g : Nat) (nonself : ∀ x, ¬ R x x) (river : R e g) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «adam» = true ∧
     (words.drop 39).take 6 = ["ונהר", "יוצא", "מעדן", "להשקות", "את", "הגן:"] ∧
     (words.drop 29).take 5 = ["ואם", "תאמר", "גן", "הוא", "עדן"]) ∧
    (e ≠ g) := by
  refine ⟨by decide, ?_⟩
  intro h; subst g; exact nonself e river

end Talmud.LakishAndTheRiverLeavingEden
