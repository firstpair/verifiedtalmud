import VerifiedTalmud.Catalog
/-! 47b:13–14. 0 hewn initially for a platform: forbidden; 1 plastered for idol worship: remove the plaster and it is permitted; 2 an idol set on it and removed: permitted. The model gives permission after the steps described. Rabbi Ammi says it applies when the plastering was on the body of the stone; anyone the model marks as so limiting is he. -/
namespace Talmud.StonePlasteredForIdolWorship
open Catalog

def paragraph13 : List String := ["מתני׳", "שלש", "אבנים", "הן", "אבן", "שחצבה", "מתחלה", "לבימוס", "הרי", "זו", "אסורה", "סיידה", "וכיידה", "לשם", "עבודת", "כוכבים", "נוטל", "מה", "שסייד", "וכייד", "ומותרת", "העמיד", "עליה", "עבודת", "כוכבים", "וסילקה", "הרי", "זו", "מותרת:"]
def paragraph14 : List String := ["גמ׳", "א\"ר", "אמי", "והוא", "שסייד", "וכייד", "בגופה", "של", "אבן"]

def words : List String := paragraph13 ++ paragraph14
abbrev status (stone : Nat) : Bool := stone ≠ 0
abbrev qualifies (p : Person) : Bool := decide (p = «rabbi-ammi»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 30).take 2 = ["א\"ר", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 1).take 3 = ["שלש", "אבנים", "הן"]) ∧
    (status 0 = false ∧ status 1 = true ∧ status 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 32).take 6 = ["והוא", "שסייד", "וכייד", "בגופה", "של", "אבן"]) ∧
    (∀ p : Person, qualifies p = true → p = «rabbi-ammi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.StonePlasteredForIdolWorship
