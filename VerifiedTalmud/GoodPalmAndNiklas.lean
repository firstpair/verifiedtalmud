import VerifiedTalmud.Catalog
/-! 14b:7–8. The flags mark something attached to the ground and the fruit of the good palm. The reading resolves the difficulty by taking the named item to be fruit. A true flag marks the name by which the item is known in the other place. The gain is recognition there, not a definition. -/
namespace Talmud.GoodPalmAndNiklas
open Catalog

def paragraph7 : List String := ["ומאי", "קשיא", "דקתני", "ר\"מ", "אומר", "אף", "דקל", "טב", "חצב", "ונקלס", "אסור", "למכור", "לעובדי", "כוכבים", "דקל", "טב", "הוא", "דלא", "מזבנינן", "הא", "דקל", "ביש", "מזבנינן", "והתנן", "אין", "מוכרין", "להם", "במחובר", "לקרקע", "א\"ל", "מאי", "דקל", "טב", "פירות", "דקל", "טב", "וכן", "אמר", "רב", "הונא", "פירות", "דקל", "טב"]
def paragraph8 : List String := ["חצב", "קשבא", "נקלס", "כי", "אתא", "רב", "דימי", "א\"ר", "חמא", "בר", "יוסף", "קורייטי", "א\"ל", "אביי", "לרב", "דימי", "תנן", "נקלס", "ולא", "ידעינן", "מהו", "ואת", "אמרת", "קורייטי", "ולא", "ידעינן", "מאי", "אהנית", "לן", "א\"ל", "אהנאי", "לכו", "דכי", "אזלת", "התם", "אמרת", "להו", "נקלס", "ולא", "ידעי", "אמרת", "להו", "קורייטי", "וידעי", "וקא", "מחוו", "לך:"]

def words : List String := paragraph7 ++ paragraph8
abbrev barredSale (attached goodFruit : Bool) := attached || goodFruit
abbrev understood (localName : Bool) := localName

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 38).take 2 = ["רב", "הונא"]) else
  if p = «rav-dimi» then decide ((words.drop 48).take 2 = ["רב", "דימי"]) else
  if p = «rebbi-hama-b-joseph» then decide ((words.drop 51).take 3 = ["חמא", "בר", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 56).take 1 = ["אביי"]) else
  false

theorem textualCase (a g : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rebbi-hama-b-joseph» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 5 = ["אין", "מוכרין", "להם", "במחובר", "לקרקע"] ∧
     (words.drop 30).take 6 = ["מאי", "דקל", "טב", "פירות", "דקל", "טב"]) ∧
    (barredSale a g = false ↔ a = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rebbi-hama-b-joseph» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 78).take 9 = ["אמרת", "להו", "נקלס", "ולא", "ידעי", "אמרת", "להו", "קורייטי", "וידעי"]) ∧
    (understood a ≠ understood b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GoodPalmAndNiklas
