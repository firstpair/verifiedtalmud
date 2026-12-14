import VerifiedTalmud.Catalog
/-! 69a:2–3. A true flag marks a statement of the law and a false flag a statement that several sages share one approach. Rank leniency by number. If Rabbi Yehuda is at least as lenient as each other view, his level bounds both. -/
namespace Talmud.OpinionNotRuling
open Catalog

def paragraph2 : List String := ["אמר", "רב", "כהנא", "אמריתא", "לשמעתא", "קמיה", "דרב", "זביד", "מנהרדעא", "ואמר", "לי", "דלמא", "רב", "עיליש", "טובל", "עמו", "בציר", "הוה", "ואמר", "רב", "נחמן", "הלכה", "כר'", "יהודה", "אמר", "ליה", "לאו", "הלכתא", "איתמר", "אלא", "שיטה", "איתמר"]
def paragraph3 : List String := ["הכי", "נמי", "מסתברא", "דאי", "לא", "תימא", "הכי", "למה", "ליה", "למיחשב", "ולמימר", "הלכה", "הלכה", "לימא", "הלכה", "כר'", "יהודה", "דמיקל", "מכולהו"]

def words : List String := paragraph2 ++ paragraph3
abbrev binding (ruling : Bool) := ruling

def inPassage (p : Person) : Bool :=
  if p = «rav-ilish» then decide ((words.drop 13).take 1 = ["עיליש"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 1 = ["נחמן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ilish» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 26).take 6 = ["לאו", "הלכתא", "איתמר", "אלא", "שיטה", "איתמר"]) ∧
    (binding h = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b y : Nat) :
    (inPassage «rav-ilish» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 45).take 6 = ["לימא", "הלכה", "כר'", "יהודה", "דמיקל", "מכולהו"]) ∧
    (a ≤ y → b ≤ y → a ≤ y ∧ b ≤ y ∧ a + b ≤ 2 * y) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OpinionNotRuling
