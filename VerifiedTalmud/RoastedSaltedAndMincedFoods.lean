import VerifiedTalmud.Catalog
/-! 51b:3–4. Restrict to food prepared in the named way. Ordinary examples are roasted meat and salted fish. The expanded formula also reaches other foods prepared that way. The listed variations of size, salt and cooking preserve the fish category. Minced sardines and brine remain outside this particular formula. -/
namespace Talmud.RoastedSaltedAndMincedFoods
open Catalog

def paragraph3 : List String := ["מתני׳", "מן", "הצלי", "אין", "אסור", "אלא", "מן", "הצלי", "של", "בשר", "דברי", "ר'", "יהודה", "צלי", "שאני", "טועם", "אסור", "בכל", "הצלויים", "מן", "המליח", "אין", "אסור", "אלא", "מן", "המליח", "של", "דג", "מליח", "שאני", "טועם", "אסור", "בכל", "המלוחים"]
def paragraph4 : List String := ["דג", "דגים", "שאני", "טועם", "אסור", "בהן", "בין", "גדולים", "בין", "קטנים", "בין", "מלוחים", "בין", "תפלים", "בין", "חיים", "בין", "מבושלים", "ומותר", "בטרית", "טרופה", "ובציר", "הנודר", "מן", "הצחנה", "אסור", "בטרית", "טרופה", "ומותר", "בציר", "ובמורייס", "הנודר", "מטרית", "טרופה", "אסור", "בציר", "ובמורייס:"]

def words : List String := paragraph3 ++ paragraph4
abbrev scope181 (ordinary explicitTaste : Bool) := ordinary || explicitTaste
inductive Fish181 where | whole | minced | brine deriving DecidableEq
abbrev fish181 (f : Fish181) := f == .whole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 1 = ["יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 12 = ["מן", "הצלי", "אין", "אסור", "אלא", "מן", "הצלי", "של", "בשר", "דברי", "ר'", "יהודה"] ∧
     (words.drop 13).take 6 = ["צלי", "שאני", "טועם", "אסור", "בכל", "הצלויים"] ∧
     (words.drop 28).take 6 = ["מליח", "שאני", "טועם", "אסור", "בכל", "המלוחים"]) ∧
    (scope181 o true ≠ scope181 o false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Fish181) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 4 = ["דג", "דגים", "שאני", "טועם"] ∧
     (words.drop 48).take 8 = ["בין", "חיים", "בין", "מבושלים", "ומותר", "בטרית", "טרופה", "ובציר"]) ∧
    (fish181 f = false ↔ f = .minced ∨ f = .brine) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RoastedSaltedAndMincedFoods
