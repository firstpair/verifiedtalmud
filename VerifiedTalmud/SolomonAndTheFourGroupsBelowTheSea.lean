import VerifiedTalmud.Catalog
/-! 62b:8. Once three oxen face each of the first three directions, the stated total of twelve determines the eastern count uniquely. Four equally sized groups exhaust the twelve supports exactly when each group contains three. -/
namespace Talmud.SolomonAndTheFourGroupsBelowTheSea
open Catalog

def words : List String := ["ואימא", "שמאל", "למזרח", "לא", "ס\"ד", "דתני", "רמי", "בר", "(יחזקיה)", "ים", "שעשה", "שלמה", "(דברי", "הימים", "ב", "ד,", "ד)", "עומד", "על", "שנים", "עשר", "(עמודים)", "בקר", "שלשה", "פונים", "צפונה", "ושלשה", "פונים", "ימה", "ושלשה", "פונים", "נגבה", "ושלשה", "פונים", "מזרחה", "כל", "פינות", "שאתה", "פונה", "לא", "יהו", "אלא", "דרך", "ימין", "למזרח"]

def count (n w s e : Nat) := n + w + s + e

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 11).take 1 = ["שלמה"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «king-solomon» = true ∧
     (words.drop 9).take 3 = ["ים", "שעשה", "שלמה"] ∧
     (words.drop 17).take 4 = ["עומד", "על", "שנים", "עשר"] ∧
     (words.drop 22).take 4 = ["בקר", "שלשה", "פונים", "צפונה"]) ∧
    (count 3 3 3 e = 12 ↔ e = 3) := by
  refine ⟨by decide, ?_⟩
  unfold count
  omega

theorem consequence (k : Nat) :
    (inPassage «king-solomon» = true ∧
     (words.drop 26).take 3 = ["ושלשה", "פונים", "ימה"] ∧
     (words.drop 29).take 3 = ["ושלשה", "פונים", "נגבה"] ∧
     (words.drop 32).take 3 = ["ושלשה", "פונים", "מזרחה"]) ∧
    (count k k k k = 12 ↔ k = 3) := by
  refine ⟨by decide, ?_⟩
  unfold count
  omega

end Talmud.SolomonAndTheFourGroupsBelowTheSea
