import VerifiedTalmud.Catalog
/-! 18b:1–2. The two readings in the discussion turn on the garment and betrayal. Among the three named interpretations, Rabbi Shimon alone combines the written tradition with the traditional reading. Giving authority to the traditional reading but not the written form selects Rabbi Akiva. Reversing those conditions selects Rabbi Eliezer. -/
namespace Talmud.AkivaEliezerAndTheTwoReadings
open Catalog

def paragraph1 : List String := ["כיון", "שפירש", "טליתו", "עליה", "שוב", "אין", "רשאי", "למוכרה", "דברי", "ר\"ע", "ר\"א", "אומר", "בבגדו", "בה", "כיון", "שבגד", "בה", "שוב", "אין", "רשאי", "למוכרה"]
def paragraph2 : List String := ["במאי", "קמיפלגי", "ר\"א", "סבר", "יש", "אם", "למסורת", "ור\"ע", "סבר", "יש", "אם", "למקרא", "ור\"ש", "סבר", "יש", "אם", "למקרא", "ולמסורת:"]

def words : List String := paragraph1 ++ paragraph2
def writing (p : Person) := p = «rabbi-eliezer-b-hyrcanus» ∨ p = «shimon-bar-yochai»
def reading (p : Person) := p = «rabbi-akiva» ∨ p = «shimon-bar-yochai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["ר\"ע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 1 = ["ר\"א"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["כיון", "שפירש", "טליתו", "עליה"] ∧
     (words.drop 14).take 3 = ["כיון", "שבגד", "בה"] ∧
     (words.drop 35).take 4 = ["יש", "אם", "למקרא", "ולמסורת:"]) ∧
    ((writing p ∧ reading p) ↔ p = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold writing reading
  grind

theorem consequence (p : Person) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 5 = ["ר\"א", "סבר", "יש", "אם", "למסורת"] ∧
     (words.drop 28).take 5 = ["ור\"ע", "סבר", "יש", "אם", "למקרא"]) ∧
    (((reading p ∧ ¬ writing p) ↔ p = «rabbi-akiva») ∧ ((writing p ∧ ¬ reading p) ↔ p = «rabbi-eliezer-b-hyrcanus»)) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  have a : «rabbi-akiva» ≠ «shimon-bar-yochai» := by decide
  have b : «rabbi-eliezer-b-hyrcanus» ≠ «shimon-bar-yochai» := by decide
  unfold reading writing
  grind

end Talmud.AkivaEliezerAndTheTwoReadings
