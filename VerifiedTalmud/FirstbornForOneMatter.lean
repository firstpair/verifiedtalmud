import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19a:6–7. The second flag is the rule that a firstborn in one respect only counts as a firstborn. Rav Sherevya shows that the clauses imply opposite values. Abaye holds throughout that such an animal does not count and rereads the first clause. -/
namespace Talmud.FirstbornForOneMatter
open Catalog

def paragraph6 : List String := ["א\"ל", "רב", "שרביא", "לאביי", "רישא", "לא", "קנסיב", "לה", "תלמודא", "בכור", "אלמא", "בכור", "לדבר", "אחד", "הוי", "בכור", "סיפא", "קנסיב", "לה", "תלמודא", "בכור", "אלמא", "בכור", "לדבר", "אחד", "לא", "הוי", "בכור"]
def paragraph7 : List String := ["אמר", "ליה", "לעולם", "בכור", "לדבר", "אחד", "לא", "הוי", "בכור", "ורישא", "ה\"ק", "אי", "זכר", "יכול", "אפי'", "יוצא", "דופן", "ת\"ל", "פטר", "רחם"]

def words : List String := paragraph6 ++ paragraph7
abbrev counts (partialOnly rule : Bool) := !partialOnly || rule

def inPassage (p : Person) : Bool :=
  if p = «rav-sherevya» then decide ((words.drop 2).take 1 = ["שרביא"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["לאביי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-sherevya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 5 = ["בכור", "לדבר", "אחד", "הוי", "בכור"] ∧
     (words.drop 22).take 6 = ["בכור", "לדבר", "אחד", "לא", "הוי", "בכור"]) ∧
    (counts true a ≠ counts true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-sherevya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 7 = ["לעולם", "בכור", "לדבר", "אחד", "לא", "הוי", "בכור"]) ∧
    (counts true false = false ∧ counts false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FirstbornForOneMatter
