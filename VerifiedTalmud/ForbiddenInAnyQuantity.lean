import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 71b:14. For the question following Rav Ashi’s report of Rav Shimi, compare a positive prohibited quantity with a hypothetical rule cancelling it in a larger ordinary quantity. Apply the mishna’s any-quantity rule to the listed examples of prohibited benefit. The next passage separately asks about extending between ordinary and sacred contexts. -/
namespace Talmud.ForbiddenInAnyQuantity
open Catalog

def words : List String := ["דהדיוט", "נמי", "תנא", "ליה", "ואלו", "אסורין", "ואוסרין", "בכל", "שהן", "יין", "נסך", "ועבודת", "כוכבים"]
def context71bp10 : List String := ["אמר", "רב", "אשי", "אמריתה", "לשמעתיה", "קמיה", "דרב", "שימי", "ואצריכן", "דאי", "מהתם", "הוה", "אמינא", "הני", "מילי", "לגבוה", "אבל", "להדיוט", "אימא", "לא"]
def context72ap1 : List String := ["צריכי", "דאי", "מהתם", "הוה", "אמינא", "להדיוט", "אבל", "לגבוה", "אימא", "לא", "נפסדינהו", "לכולהו"]


def forbidden (bad good : Nat) (anyAmount : Bool) :=
  if anyAmount then decide (0 < bad) else decide (0 < bad ∧ good ≤ bad)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context71bp10.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rav-shimi-zevachim-71b» then decide ((context71bp10.drop 6).take 2 = ["דרב", "שימי"]) else
  false

theorem anyPositiveAmount (b g : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-shimi-zevachim-71b» = true ∧
     (words.drop 4).take 5 = ["ואלו", "אסורין", "ואוסרין", "בכל", "שהן"]) ∧
    (forbidden b g true ≠ forbidden b g false ↔ 0 < b ∧ b < g) := by
  refine ⟨by decide, ?_⟩
  simp [forbidden] <;> omega

theorem ordinaryUses (b g n : Nat) :
    (inPassage «rav-shimi-zevachim-71b» = true ∧
     (context72ap1.drop 0).take 3 = ["צריכי", "דאי", "מהתם"] ∧
     (words.drop 9).take 4 = ["יין", "נסך", "ועבודת", "כוכבים"]) ∧
    (0 < b → forbidden b (g+n) true = true ∧ forbidden b g true = forbidden b (g+n) true) := by
  refine ⟨by decide, ?_⟩
  simp [forbidden]

end Talmud.ForbiddenInAnyQuantity
