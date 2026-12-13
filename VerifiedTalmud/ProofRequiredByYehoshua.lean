import VerifiedTalmud.Catalog
/-! 13a:10. Given the woman’s statement in the Mishnah, the uncorroborated account is accepted by precisely Rabban Gamliel and Rabbi Eliezer in this comparison. Only Rabbi Yehoshua’s stated threshold distinguishes an uncorroborated account from one with supporting proof. -/
namespace Talmud.ProofRequiredByYehoshua
open Catalog

def words : List String := ["מתני׳", "ראוה", "מדברת", "עם", "אחד", "ואמרו", "לה", "מה", "טיבו", "של", "איש", "זה", "איש", "פלוני", "וכהן", "הוא", "רבן", "גמליאל", "ורבי", "אליעזר", "אומרים", "נאמנת", "ור'", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין", "אלא", "הרי", "זו", "בחזקת", "בעולה", "לנתין", "ולממזר", "עד", "שתביא", "ראיה", "לדבריה"]

def accepts (p : Person) (proof : Bool) := decide (p = «rabban-gamliel» ∨ p = «rabbi-eliezer-b-hyrcanus») || (decide (p = «rabbi-yehoshua-b-hananyah») && proof)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 16).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 2 = ["ורבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 1 = ["יהושע"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 20).take 2 = ["אומרים", "נאמנת"] ∧
     (words.drop 36).take 4 = ["עד", "שתביא", "ראיה", "לדבריה"]) ∧
    (accepts p false = true ↔ p = «rabban-gamliel» ∨ p = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  simp [accepts]

theorem consequence (p : Person) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 4 = ["לא", "מפיה", "אנו", "חיין"] ∧
     (words.drop 36).take 4 = ["עד", "שתביא", "ראיה", "לדבריה"]) ∧
    (accepts p true ≠ accepts p false ↔ p = «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «rabbi-yehoshua-b-hananyah»
  · subst p
    decide
  · simp [accepts,h]

end Talmud.ProofRequiredByYehoshua
