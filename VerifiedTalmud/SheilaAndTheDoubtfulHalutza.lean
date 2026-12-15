import VerifiedTalmud.Catalog
/-! 24a:2–3. Check both brothers independently. Set extension to doubt false under Sheila’s explanation and consider this restriction alone. Treat the verse as support for the enactment, preserving the distinction between definite and doubtful status. -/
namespace Talmud.SheilaAndTheDoubtfulHalutza
open Catalog

def paragraph2 : List String := ["קדמו", "וכנסו", "אין", "מוציאין", "כו':", "תני", "שילא", "ואפי'", "שניהם", "כהנים", "מ\"ט", "חלוצה", "דרבנן", "היא", "וספק", "חלוצה", "לא", "גזרו", "בהו", "רבנן"]
def paragraph3 : List String := ["וחלוצה", "דרבנן", "היא", "והתניא", "(ויקרא", "כא,", "ז)", "גרושה", "אין", "לי", "אלא", "גרושה", "חלוצה", "מנין", "ת\"ל", "ואשה", "מדרבנן", "הוא", "וקרא", "אסמכתא", "בעלמא", "הוא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev applies (priest certain extended : Bool) := priest && (certain || extended)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((words.drop 6).take 1 = ["שילא"]) else
  false

theorem textualCase (p q : Bool) :
    (inPassage «rabbi-sheila» = true ∧
     (words.drop 0).take 4 = ["קדמו", "וכנסו", "אין", "מוציאין"] ∧
     (words.drop 7).take 3 = ["ואפי'", "שניהם", "כהנים"] ∧
     (words.drop 14).take 6 = ["וספק", "חלוצה", "לא", "גזרו", "בהו", "רבנן"]) ∧
    (applies p false false = false ∧ applies q false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-sheila» = true ∧
     (words.drop 32).take 2 = ["חלוצה", "מנין"] ∧
     (words.drop 36).take 6 = ["מדרבנן", "הוא", "וקרא", "אסמכתא", "בעלמא", "הוא:"]) ∧
    (applies true c true ≠ applies true c false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SheilaAndTheDoubtfulHalutza
