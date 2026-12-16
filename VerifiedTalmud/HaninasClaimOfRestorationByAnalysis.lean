import VerifiedTalmud.Catalog
/-! 103b:18. The opening names both disputants. In the speech formula the prefixed preposition marks Rabbi Ḥiyya as addressee and leaves Rabbi Ḥanina as speaker. Index teachings by natural numbers. Under the hypothetical loss of every teaching, recovering each lost item by analysis amounts to recovering all of them. This expresses the claim conditionally. -/
namespace Talmud.HaninasClaimOfRestorationByAnalysis
open Catalog

def words : List String := ["והיינו", "דכי", "הוו", "מינצו", "ר'", "חנינא", "ור'", "חייא", "א\"ל", "ר'", "חנינא", "לר'", "חייא", "בהדי", "דידי", "מינצת", "דאם", "חס", "ושלום", "נשתכחה", "תורה", "מישראל", "מהדרנא", "ליה", "מפלפולי"]

abbrev recover173 (known restored : Nat → Prop) := ∀ i, ¬ known i → restored i

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 5).take 1 = ["חנינא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 7).take 1 = ["חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 4).take 4 = ["ר'", "חנינא", "ור'", "חייא"] ∧
     (words.drop 8).take 5 = ["א\"ל", "ר'", "חנינא", "לר'", "חייא"]) ∧
    ((words.drop 8).take 5 = ["א\"ל","ר'","חנינא","לר'","חייא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k r : Nat → Prop) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 16).take 9 = ["דאם", "חס", "ושלום", "נשתכחה", "תורה", "מישראל", "מהדרנא", "ליה", "מפלפולי"]) ∧
    ((∀ i, ¬ k i) → (recover173 k r ↔ ∀ i, r i)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨fun f i => f i (h i), fun f i _ => f i⟩

end Talmud.HaninasClaimOfRestorationByAnalysis
