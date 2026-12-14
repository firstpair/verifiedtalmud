import VerifiedTalmud.Catalog
/-! 10b:11–13. The first flag marks that the agent performed his agency, the second asks about the owner. If he did, the owner misused it; if not, the agent did. Misuse learns “sin” from teruma: a person’s agent is like himself, so the owner is liable when the agency is done. -/
namespace Talmud.AgentAndOwnerMisuse
open Catalog

def paragraph11 : List String := ["מעילות:", "מיכתב", "כתיבן", "אמר", "רמי", "בר", "חמא", "לא", "נצרכא", "אלא", "לכדתנן", "השליח", "שעשה", "שליחותו", "בעל", "הבית", "מעל", "לא", "עשה", "שליחותו", "שליח", "מעל"]
def paragraph12 : List String := ["וכי", "עשה", "שליחותו", "אמאי", "מעל", "וכי", "זה", "חוטא", "וזה", "מתחייב", "היינו", "כהררין", "התלויין", "בשערה"]
def paragraph13 : List String := ["אמר", "רבא", "ומאי", "קושיא", "דלמא", "שאני", "מעילה", "דילפא", "חטא", "חטא", "מתרומה", "מה", "התם", "שלוחו", "של", "אדם", "כמותו", "אף", "כאן", "שלוחו", "של", "אדם", "כמותו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev misuser (performed isOwner : Bool) := performed == isOwner

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 3).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 36).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["השליח", "שעשה", "שליחותו", "בעל", "הבית", "מעל"]) ∧
    (misuser p true = p ∧ misuser p false = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 4 = ["שלוחו", "של", "אדם", "כמותו"]) ∧
    (misuser true true = true ∧ misuser true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentAndOwnerMisuse
