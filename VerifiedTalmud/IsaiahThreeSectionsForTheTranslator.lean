import VerifiedTalmud.Catalog
/-! 24a:1–4. Use the three separate Isaiah passages as the split case. Compare only a single unit with three distinct units. Use the initial rule here. Finishing the skip exactly when translation ends introduces no gap. -/
namespace Talmud.IsaiahThreeSectionsForTheTranslator
open Catalog

def paragraph1 : List String := ["ובנביא", "שלשה", "היו", "שלשתן", "שלש", "פרשיות", "קורין", "אחד", "אחד"]
def paragraph2 : List String := ["מדלגין", "בנביא", "ואין", "מדלגין", "בתורה", "ועד", "כמה", "הוא", "מדלג", "עד", "כדי", "שלא", "יפסוק", "המתורגמן:"]
def paragraph3 : List String := ["גמ׳", "הני", "ג'", "פסוקין", "כנגד", "מי", "אמר", "רב", "אסי", "כנגד", "תורה", "נביאים", "וכתובים"]
def paragraph4 : List String := ["ולא", "יקרא", "למתורגמן", "יותר", "מפסוק", "אחד", "ובנביא", "ג'", "פסוקים", "ואם", "היו", "שלשתן", "שלש", "פרשיות", "קורא", "אחד", "אחד", "כגון", "(ישעיהו", "נב,", "ג)", "כי", "כה", "אמר", "ה'", "חנם", "נמכרתם", "(ישעיהו", "נב,", "ד)", "כי", "כה", "אמר", "ה'", "אלהים", "מצרים", "ירד", "עמי", "בראשונה", "(ישעיהו", "נב,", "ה)", "ועתה", "מה", "לי", "פה", "נאם", "ה':"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev batch (prophets splitSections : Bool) : Nat := if prophets && !splitSections then 3 else 1
abbrev skipOK (prophets : Bool) (delay remaining : Nat) := prophets = true ∧ delay ≤ remaining

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 54).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 2 = ["ובנביא", "שלשה"] ∧
     (words.drop 2).take 7 = ["היו", "שלשתן", "שלש", "פרשיות", "קורין", "אחד", "אחד"] ∧
     (words.drop 53).take 4 = ["כגון", "(ישעיהו", "נב,", "ג)"]) ∧
    ((batch p s = 3 ↔ p = true ∧ s = false) ∧ batch true true = 1) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (t : Nat) :
    (inPassage «isaiah» = true ∧
     (words.drop 9).take 5 = ["מדלגין", "בנביא", "ואין", "מדלגין", "בתורה"] ∧
     (words.drop 18).take 5 = ["עד", "כדי", "שלא", "יפסוק", "המתורגמן:"]) ∧
    (skipOK true t t ∧ ¬ skipOK true (t+1) t ∧ ¬ skipOK false 0 t) := by
  refine ⟨by decide, ?_⟩
  simp [skipOK]

end Talmud.IsaiahThreeSectionsForTheTranslator
