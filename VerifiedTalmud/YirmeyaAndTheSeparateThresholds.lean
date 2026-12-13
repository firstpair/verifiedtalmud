import VerifiedTalmud.Catalog
/-! 73b:14–16. With food and drink measured against their respective thresholds, the negation of reaching either one is exactly falling short in both. The next explanation is attributed alternatively to Yirmeya. Two positive half measures of different kinds are each short of the respective full amount. This calculation does not settle the disputed status of eating less than the required amount. -/
namespace Talmud.YirmeyaAndTheSeparateThresholds
open Catalog

def paragraph14 : List String := ["האוכל", "ככותבת", "הגסה", "כמוה", "וכגרעינתה", "והשותה", "מלא", "לוגמיו", "חייב", "כל", "האוכלים", "מצטרפין", "לככותבת", "וכל", "המשקין", "מצטרפין", "למלא", "לוגמיו", "האוכל", "ושותה", "אין", "מצטרפין"]
def paragraph15 : List String := ["גמ׳", "אסור", "ענוש", "כרת", "הוא", "אמר", "רבי", "אילא", "ואיתימא", "רבי", "ירמיה", "לא", "נצרכה", "אלא", "לחצי", "שיעור"]
def paragraph16 : List String := ["הניחא", "למאן", "דאמר", "חצי", "שיעור", "אסור", "מן", "התורה", "אלא", "למאן", "דאמר", "חצי", "שיעור", "מותר", "מן", "התורה", "מאי", "איכא", "למימר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
def reaches (food drink fTarget dTarget : Nat) := fTarget ≤ food ∨ dTarget ≤ drink

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 30).take 3 = ["ואיתימא", "רבי", "ירמיה"]) else
  false

theorem textualCase (f d a b : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 9).take 4 = ["כל", "האוכלים", "מצטרפין", "לככותבת"] ∧
     (words.drop 13).take 5 = ["וכל", "המשקין", "מצטרפין", "למלא", "לוגמיו"] ∧
     (words.drop 20).take 2 = ["אין", "מצטרפין"]) ∧
    (¬ reaches f d a b ↔ f < a ∧ d < b) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem consequence (f d : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 33).take 5 = ["לא", "נצרכה", "אלא", "לחצי", "שיעור"] ∧
     (words.drop 41).take 5 = ["חצי", "שיעור", "אסור", "מן", "התורה"] ∧
     (words.drop 49).take 5 = ["חצי", "שיעור", "מותר", "מן", "התורה"]) ∧
    (0 < f → 0 < d → ¬ reaches f d (2*f) (2*d)) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

end Talmud.YirmeyaAndTheSeparateThresholds
