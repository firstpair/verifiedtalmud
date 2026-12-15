import VerifiedTalmud.Catalog
/-! 109a:21–22. If it spoke of slaughter, why say “unwittingly”? Even a deliberate slaughterer may serve. The flags mark slaughter only, a deliberate act and Rav Sheshet’s view. The baraita speaks of slaughter, and a deliberate slaughterer is disqualified, for he has become a servant of idolatry; an unwitting one may serve. -/
namespace Talmud.ShesetOnDeliberateIdolatrousSlaughter
open Catalog

def paragraph21 : List String := ["במאי", "אילימא", "בשחיטה", "מאי", "איריא", "שוגג", "אפילו", "מזיד", "נמי", "אלא", "לאו", "בזריקה"]
def paragraph22 : List String := ["ורב", "ששת", "אמר", "לך", "לעולם", "בשחיטה", "ובמזיד", "לא", "נעשה", "משרת", "לעבודת", "כוכבים"]

def words : List String := paragraph21 ++ paragraph22
abbrev servesAfter (slaughterOnly deliberate sheshet : Bool) : Bool := !deliberate || (slaughterOnly && !sheshet)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 12).take 2 = ["ורב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 6 = ["מאי", "איריא", "שוגג", "אפילו", "מזיד", "נמי"]) ∧
    (servesAfter true true false = true ∧ servesAfter false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 18).take 6 = ["ובמזיד", "לא", "נעשה", "משרת", "לעבודת", "כוכבים"]) ∧
    (servesAfter true true true = false ∧ servesAfter s false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShesetOnDeliberateIdolatrousSlaughter
