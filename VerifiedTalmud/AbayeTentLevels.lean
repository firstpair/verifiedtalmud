import VerifiedTalmud.Catalog
/-! 138a:1–2. Number the grades from zero: permitted at the outset, exempt but forbidden, and liable to a sin offering. With the same numbering the exempt but forbidden grade lies strictly between the other two. -/
namespace Talmud.AbayeTentLevels
open Catalog

def paragraph1 : List String := ["אלא", "אמר", "אביי", "מדרבנן", "היא", "שלא", "יעשה", "כדרך", "שהוא", "עושה", "בחול"]
def paragraph2 : List String := ["מנקיט", "אביי", "חומרי", "מתניתא", "ותני", "הגוד", "והמשמרת", "כילה", "וכסא", "גלין", "לא", "יעשה", "ואם", "עשה", "פטור", "אבל", "אסור", "אהלי", "קבע", "לא", "יעשה", "ואם", "עשה", "חייב", "חטאת", "אבל", "מטה", "וכסא", "טרסקל", "ואסלא", "מותר", "לנטותן", "לכתחילה:"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 7 = ["לא", "יעשה", "ואם", "עשה", "פטור", "אבל", "אסור"] ∧
     (words.drop 30).take 6 = ["לא", "יעשה", "ואם", "עשה", "חייב", "חטאת"] ∧
     (words.drop 41).take 3 = ["מותר", "לנטותן", "לכתחילה:"]) ∧
    (k < 3 → k = 0 ∨ k = 1 ∨ k = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p e l : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 6 = ["שלא", "יעשה", "כדרך", "שהוא", "עושה", "בחול"]) ∧
    (p = 0 → e = 1 → l = 2 → p < e ∧ e < l) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AbayeTentLevels
