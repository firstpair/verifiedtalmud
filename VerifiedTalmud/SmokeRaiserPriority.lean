import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SmokeRaiserPriority
open Catalog

/- SOURCE: Yoma 53a:10–11.
MODELING: Formalize the priority objection conditionally. If needing a supplementary proof means the root is weaker, compare it with the stated report that the root reaches the required extent. No score is assigned by the text. -/

def priority (p : Person) (leaf : Nat) (root : Nat) := p=«rav-yosef-b-chiyya» ∧ root<leaf

def rootReport (p : Person) (root : Nat) (minimum : Nat) := p=abaye ∧ minimum≤root

def attribution11 : List String := ["א\"ל", "אביי", "והא", "איפכא", "תניא", "דתניא", "נתן", "בה", "עיקר", "מעלה", "עשן", "היה", "מתמר", "ועולה", "כמקל", "עד", "שמגיע", "לשמי", "קורה", "כיון", "שהגיע", "לשמי", "קורה", "ממשמש", "ויורד", "בכותלים", "עד", "שנתמלא", "הבית", "עשן.", "שנאמר", "(ישעיהו", "ו,", "ד)", "והבית", "ימלא", "עשן"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution11.drop 31).take 1 = ["(ישעיהו"]) else
  false

theorem jointPossibility (leaf : Nat) (root : Nat) (minimum : Nat) : (participant «isaiah» = true) ∧
    (priority «rav-yosef-b-chiyya» leaf root → rootReport abaye root minimum → minimum<leaf) := by
  refine ⟨by decide, ?_⟩
  unfold priority rootReport at *
  grind

theorem missingPremise (leaf : Nat) (root : Nat) (minimum : Nat) : (participant «isaiah» = true) ∧
    (leaf≤minimum → rootReport abaye root minimum → ¬priority «rav-yosef-b-chiyya» leaf root) := by
  refine ⟨by decide, ?_⟩
  unfold priority rootReport at *
  grind

end Talmud.SmokeRaiserPriority
