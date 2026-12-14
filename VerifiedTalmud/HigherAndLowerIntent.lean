import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2a:4–5. Rank sanctity by a number. The offering is valid when the intended rank is at least its own. The equal case is the proper designation. Give offerings of lesser sanctity rank one and those of the highest sanctity rank two. -/
namespace Talmud.HigherAndLowerIntent
open Catalog

def paragraph4 : List String := ["שמעון", "אחי", "עזריה", "אומר", "שחטן", "לשם", "גבוה", "מהן", "כשרין", "לשם", "נמוך", "מהן", "פסולין"]
def paragraph5 : List String := ["כיצד", "קדשי", "קדשים", "ששחטן", "לשם", "קדשים", "קלים", "פסולין", "קדשים", "קלים", "ששחטן", "לשם", "קדשי", "קדשים", "כשרין", "הבכור", "והמעשר", "ששחטן", "לשם", "שלמים", "כשרין", "שלמים", "ששחטן", "לשם", "בכור", "ולשם", "מעשר", "פסולין:"]

def words : List String := paragraph4 ++ paragraph5
abbrev valid (own intended : Nat) : Prop := own ≤ intended

def inPassage (p : Person) : Bool :=
  if p = «shimon-brother-of-azariah» then decide ((words.drop 0).take 3 = ["שמעון", "אחי", "עזריה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shimon-brother-of-azariah» = true ∧
     (words.drop 4).take 9 = ["שחטן", "לשם", "גבוה", "מהן", "כשרין", "לשם", "נמוך", "מהן", "פסולין"]) ∧
    (valid a b ↔ a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold valid
  omega

theorem consequence  :
    (inPassage «shimon-brother-of-azariah» = true ∧
     (words.drop 14).take 14 = ["קדשי", "קדשים", "ששחטן", "לשם", "קדשים", "קלים", "פסולין", "קדשים", "קלים", "ששחטן", "לשם", "קדשי", "קדשים", "כשרין"]) ∧
    (¬ valid 2 1 ∧ valid 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HigherAndLowerIntent
