import VerifiedTalmud.Catalog
/-! 23b:3. Model the opportunity to earn merit by the number of available commandments. A larger opportunity set need not increase the number actually fulfilled. -/
namespace Talmud.MeritAndOpportunity
open Catalog

def words : List String := ["ר'", "חנניא", "בן", "עקשיא", "אומר", "רצה", "הקב\"ה", "לזכות", "את", "ישראל", "לפיכך", "הרבה", "להם", "תורה", "ומצות", "שנאמר", "(ישעיהו", "מב,", "כא)", "ה'", "חפץ", "למען", "צדקו", "יגדיל", "תורה", "ויאדיר:"]

def feasible (opportunities fulfilled : Nat) := fulfilled ≤ opportunities

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananya-b-akashya» then decide ((words.drop 0).take 4 = ["ר'", "חנניא", "בן", "עקשיא"]) else
  false

theorem expansion (n added done : Nat) (h : feasible n done) :
    (inPassage «rabbi-hananya-b-akashya» = true ∧
     (words.drop 5).take 5 = ["רצה", "הקב\"ה", "לזכות", "את", "ישראל"] ∧
     (words.drop 10).take 5 = ["לפיכך", "הרבה", "להם", "תורה", "ומצות"]) ∧
    (feasible (n + added) done) := by
  refine ⟨by decide, ?_⟩
  unfold feasible at *
  omega

theorem newBound (n added : Nat) :
    (inPassage «rabbi-hananya-b-akashya» = true ∧
     (words.drop 23).take 3 = ["יגדיל", "תורה", "ויאדיר:"]) ∧
    ((∃ k, feasible (n + added) k ∧ ¬ feasible n k) ↔ 0 < added) := by
  refine ⟨by decide, ?_⟩
  unfold feasible
  constructor
  · rintro ⟨k,h⟩; omega
  · intro h; exact ⟨n+1, by omega⟩

end Talmud.MeritAndOpportunity
