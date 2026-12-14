import VerifiedTalmud.Catalog
/-! 66a:18. Count the thirteen sieves of the description. Subtraction is on natural numbers. The pair records ḥalla and tithe. A true flag selects Rabbi Akiva’s view. -/
namespace Talmud.OmerFlourDuties
open Catalog

def words : List String := ["נתנוהו", "לאבוב", "ואבוב", "היה", "מנוקב", "כדי", "שיהא", "האור", "שולט", "בכולו", "שטחוהו", "בעזרה", "והרוח", "מנשבת", "בו", "נתנוהו", "לריחים", "של", "גרוסות", "והוציאו", "ממנו", "עשרון", "שהוא", "מנופה", "בשלש", "עשרה", "נפה", "והשאר", "נפדה", "ונאכל", "לכל", "אדם", "וחייב", "בחלה", "ופטור", "מן", "המעשר", "ר'", "עקיבא", "מחייב", "בחלה", "ובמעשרות:"]

abbrev duties (akiva : Bool) := (true, akiva)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 38).take 1 = ["עקיבא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 6 = ["עשרון", "שהוא", "מנופה", "בשלש", "עשרה", "נפה"]) ∧
    (k ≤ 13 → (13 - k) + k = 13) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 5 = ["וחייב", "בחלה", "ופטור", "מן", "המעשר"] ∧
     (words.drop 39).take 3 = ["מחייב", "בחלה", "ובמעשרות:"]) ∧
    (duties a = duties b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OmerFlourDuties
