import VerifiedTalmud.Catalog
/-! 140b:23, 140b:24, 140b:25. Compare the report from Rav by Rav Yehuda with a direct contact reading. A bird seated between them fails the position test. One seated directly on them passes both. Reserve hovering for the final clause. Use the counterfactual fall onto the eggs if support is withdrawn. For the proposed reading, position above with no present contact is decisive only when that fall is direct. In the proposed reply restrict the sitting cases to actual contact. They then cannot distinguish the tests. The continuation explains why a separate case of hovering with wing contact was worth giving. -/
namespace Talmud.AboveTheNestBetweenBranches
open Catalog

def paragraph23 : List String := ["איכא", "דאמרי", "לימא", "מסייע", "ליה", "היתה", "יושבת", "ביניהן", "פטור", "מלשלח", "על", "גביהן", "חייב", "לשלח", "היתה", "מעופפת", "אפי'", "כנפיה", "נוגעות", "בקן", "פטור", "מלשלח"]
def paragraph24 : List String := ["מאי", "לאו", "על", "גביהן", "דומיא", "דביניהן", "מה", "ביניהן", "דלא", "נגעה", "עלייהו", "אף", "על", "גביהן", "דלא", "נגעה", "עלייהו", "והיינו", "רובדי", "אילן"]
def paragraph25 : List String := ["לא", "על", "גביהן", "דומיא", "דביניהן", "מה", "ביניהן", "דנגעה", "בהו", "אף", "על", "גביהן", "דנגעה", "בהו", "אבל", "רובדי", "אילן", "פטור", "אי", "הכי", "אדקתני", "סיפא", "היתה", "מעופפת", "אפי'", "כנפיה", "נוגעות", "בקן", "פטור"]
def context140bp16 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "היתה", "יושבת", "בין", "שני", "רובדי", "אילן", "רואים", "כל", "שאם", "תשמט", "נופלת", "עליהם", "חייב", "לשלח", "ואם", "לאו", "פטור"]
def context141ap1 : List String := ["ליתני", "רובדי", "אילן", "וכ\"ש", "מעופפת", "מעופפת", "איצטריך", "ליה", "דאפי'", "כנפיה", "נוגעות", "בקן", "פטור", "מלשלח"]
def words : List String := paragraph23 ++ paragraph24 ++ paragraph25

def sitting (over touches straightDrop : Bool) := over && (touches || straightDrop)
def strict (over touches : Bool) := over && touches

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context140bp16.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context140bp16.drop 3).take 3 = ["אמר", "רב", "היתה"]) else
  false

theorem fixedCases (t d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 9 = ["היתה", "יושבת", "ביניהן", "פטור", "מלשלח", "על", "גביהן", "חייב", "לשלח"]) ∧
    (sitting false t d = strict false t ∧ sitting true true d = strict true true ∧ strict true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem vertical (above t d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 33).take 9 = ["אף", "על", "גביהן", "דלא", "נגעה", "עלייהו", "והיינו", "רובדי", "אילן"]) ∧
    (sitting above t d ≠ strict above t ↔ above = true ∧ t = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases above <;> cases t <;> cases d <;> decide

theorem reply (a d : Bool) :
    ((context141ap1.drop 5).take 3 = ["מעופפת", "איצטריך", "ליה"] ∧
     (words.drop 51).take 9 = ["אף", "על", "גביהן", "דנגעה", "בהו", "אבל", "רובדי", "אילן", "פטור"] ∧
     (words.drop 67).take 4 = ["כנפיה", "נוגעות", "בקן", "פטור"]) ∧
    (sitting a true d = strict a true ∧ strict true false = false ∧ sitting true false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.AboveTheNestBetweenBranches
