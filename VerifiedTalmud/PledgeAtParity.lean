import VerifiedTalmud.Catalog
/-! 115a:18–19. Restrict the model to a loan of one hundred against property worth two hundred, or an equal valuation. True denotes equality. Use the passage’s closing decision for the disputed equal valuation. Compare only Amemar and Mar Zutra. -/
namespace Talmud.PledgeAtParity
open Catalog

def paragraph18 : List String := ["משכנתא", "שוי", "מאתן", "במאה", "עשו", "בו", "תקנת", "השוק", "שוה", "בשוה", "אמימר", "אמר", "לא", "עשו", "בו", "תקנת", "השוק", "מר", "זוטרא", "אמר", "עשו", "בו", "תקנת", "השוק"]
def paragraph19 : List String := ["(והלכתא", "עשו", "בו", "תקנת", "השוק)"]

def words : List String := paragraph18 ++ paragraph19
abbrev covered (speaker : Person) (equal : Bool) := !equal || decide (speaker = «mar-zutra»)

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 10).take 1 = ["אמימר"]) else
  if p = «mar-zutra» then decide ((words.drop 18).take 1 = ["זוטרא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 1).take 3 = ["שוי", "מאתן", "במאה"] ∧
     (words.drop 8).take 2 = ["שוה", "בשוה"]) ∧
    (covered «amemar» e ≠ covered «mar-zutra» e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 24).take 5 = ["(והלכתא", "עשו", "בו", "תקנת", "השוק)"]) ∧
    (covered «mar-zutra» e = true ∧ (covered «amemar» e = true ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PledgeAtParity
