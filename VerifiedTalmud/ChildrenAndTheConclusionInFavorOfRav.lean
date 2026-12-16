import VerifiedTalmud.Catalog
/-! 112b:1–3. In the disputed setting compare limiting compulsory halitza to a woman with children with Rav’s conclusion covering either case. Hold the remaining facts fixed. Only the unrestricted reading makes the two outcomes equal. -/
namespace Talmud.ChildrenAndTheConclusionInFavorOfRav
open Catalog

def paragraph1 : List String := ["מבקשין", "מיבעי", "ליה", "הכא", "במאי", "עסקינן", "באשה", "שיש", "לה", "בנים", "דכולי", "האי", "לא", "מסקה", "אדעתה"]
def paragraph2 : List String := ["אבל", "אין", "לה", "בנים", "מאי", "מבקשין", "אדתני", "אם", "נתכוונה", "לכך", "אפילו", "בחיי", "בעלה", "מבקשין", "ממנו", "שיחלוץ", "לה", "ליפלוג", "וליתני", "בדידה", "במה", "דברים", "אמורים", "בשיש", "לה", "בנים", "אבל", "אין", "לה", "בנים", "מבקשין"]
def paragraph3 : List String := ["אלא", "שמע", "מינה", "לא", "שנא", "יש", "לה", "בנים", "ולא", "שנא", "אין", "לה", "בנים", "כופין", "אותו", "כרב", "שמע", "מינה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev compels113 (restrict children : Bool) := !restrict || children

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 61).take 1 = ["כרב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["באשה", "שיש", "לה", "בנים"] ∧
     (words.drop 49).take 13 = ["לא", "שנא", "יש", "לה", "בנים", "ולא", "שנא", "אין", "לה", "בנים", "כופין", "אותו", "כרב"]) ∧
    (compels113 true c ≠ compels113 false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 49).take 10 = ["לא", "שנא", "יש", "לה", "בנים", "ולא", "שנא", "אין", "לה", "בנים"] ∧
     (words.drop 59).take 3 = ["כופין", "אותו", "כרב"]) ∧
    (compels113 r true = compels113 r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ChildrenAndTheConclusionInFavorOfRav
