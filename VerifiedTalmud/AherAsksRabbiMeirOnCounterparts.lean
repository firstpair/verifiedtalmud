import VerifiedTalmud.Catalog
/-! 15a:8. He lists two kinds, land and water, each created with its counterpart: mountains and hills, seas and rivers. Aḥer is Elisha ben Abuya; ר"מ is Rabbi Meir. Every creation has a counterpart, so the number of creations is twice the number of kinds. -/
namespace Talmud.AherAsksRabbiMeirOnCounterparts
open Catalog

def words : List String := ["שאל", "אחר", "את", "ר\"מ", "לאחר", "שיצא", "לתרבות", "רעה", "א\"ל", "מאי", "דכתיב", "(קהלת", "ז,", "יד)", "גם", "את", "זה", "לעומת", "זה", "עשה", "האלהים", "אמר", "לו", "כל", "מה", "שברא", "הקב\"ה", "ברא", "כנגדו", "ברא", "הרים", "ברא", "גבעות", "ברא", "ימים", "ברא", "נהרות"]

abbrev creations (kinds : Nat) : Nat := 2 * kinds

def inPassage (p : Person) : Bool :=
  if p = «elisha-ben-abuya» then decide ((words.drop 0).take 2 = ["שאל", "אחר"]) else
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["את", "ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «elisha-ben-abuya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 8 = ["ברא", "הרים", "ברא", "גבעות", "ברא", "ימים", "ברא", "נהרות"]) ∧
    (creations 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «elisha-ben-abuya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 6 = ["כל", "מה", "שברא", "הקב\"ה", "ברא", "כנגדו"]) ∧
    (creations n = n + n) := by
  refine ⟨by decide, ?_⟩
  unfold creations
  omega

end Talmud.AherAsksRabbiMeirOnCounterparts
