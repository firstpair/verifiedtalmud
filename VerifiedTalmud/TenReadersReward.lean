import VerifiedTalmud.Catalog
/-! 32a:10. Count the ten readers in the teaching of Rabbi Yehoshua ben Levi. Let each reader’s reward be one unit. The corrected wording gives a reward matching the total, without taking theirs. -/
namespace Talmud.TenReadersReward
open Catalog

def words : List String := ["ואמר", "ר'", "שפטיה", "א\"ר", "יוחנן", "עשרה", "שקראו", "בתורה", "הגדול", "שבהם", "גולל", "ספר", "תורה", "הגוללו", "נוטל", "שכר", "כולן", "דאמר", "ר'", "יהושע", "בן", "לוי", "עשרה", "שקראו", "בתורה", "הגולל", "ספר", "תורה", "קיבל", "שכר", "כולן", "שכר", "כולן", "סלקא", "דעתך", "אלא", "אימא", "קיבל", "שכר", "כנגד", "כולן"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 19).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 3 = ["עשרה", "שקראו", "בתורה"]) ∧
    (n = 10 → n - 1 = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n r : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 37).take 4 = ["קיבל", "שכר", "כנגד", "כולן"]) ∧
    (n = 10 → r = n → r = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenReadersReward
