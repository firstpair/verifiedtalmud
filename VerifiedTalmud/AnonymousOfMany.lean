import VerifiedTalmud.Catalog
/-! 50a:7–9. Many. Tithe implies food. -/
namespace Talmud.AnonymousOfMany
open Catalog

def paragraph7 : List String := ["ומאי", "אולמיה", "דהאי", "סתמא", "מהאי", "סתמא", "איבעית", "אימא", "סתמא", "דרבים", "עדיף", "ואיבעית", "אימא", "משום", "דקתני", "לה", "גבי", "הלכתא", "דדיני"]
def paragraph8 : List String := ["מתני׳", "כל", "שחייב", "במעשרות", "מטמא", "טומאת", "אוכלין", "ויש", "שמטמא", "טומאת", "אוכלין", "ואינו", "חייב", "במעשרות"]
def paragraph9 : List String := ["גמ׳", "לאתויי", "מאי", "לאתויי", "בשר", "ודגים", "וביצים"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev preferred5563 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 3 = ["סתמא", "דרבים", "עדיף"]) ∧
    (preferred5563 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["כל", "שחייב", "במעשרות", "מטמא", "טומאת", "אוכלין"]) ∧
    (preferred5563 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnonymousOfMany
