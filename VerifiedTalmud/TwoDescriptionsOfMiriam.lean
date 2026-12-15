import VerifiedTalmud.Catalog
/-! 12a:5–6. Apply the passage’s identification of Miriam to both stages, separating person and epithet. False denotes the earlier stage and true the later one in this interpretation of Chronicles. -/
namespace Talmud.TwoDescriptionsOfMiriam
open Catalog

def paragraph5 : List String := ["(דברי", "הימים", "א", "ד,", "ה)", "ולאשחור", "אבי", "תקוע", "היו", "שתי", "נשים", "חלאה", "ונערה", "אשחור", "זה", "כלב", "ולמה", "נקרא", "שמו", "אשחור", "שהושחרו", "פניו", "בתעניות", "אבי", "שנעשה", "לה", "כאב", "תקוע", "שתקע", "את", "לבו", "לאביו", "שבשמים"]
def paragraph6 : List String := ["היו", "שתי", "נשים", "נעשה", "מרים", "כשתי", "נשים", "חלאה", "ונערה", "לא", "חלאה", "ונערה", "הואי", "אלא", "בתחילה", "חלאה", "ולבסוף", "נערה"]

def words : List String := paragraph5 ++ paragraph6
abbrev figure (later : Bool) := ("מרים", if later then "נערה" else "חלאה")

def inPassage (p : Person) : Bool :=
  if p = «caleb-b-hesron» then decide ((words.drop 15).take 1 = ["כלב"]) else
  if p = «miriam» then decide ((words.drop 37).take 1 = ["מרים"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «caleb-b-hesron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 13).take 3 = ["אשחור", "זה", "כלב"] ∧
     (words.drop 36).take 4 = ["נעשה", "מרים", "כשתי", "נשים"]) ∧
    ((figure t).1 = (figure (!t)).1 ∧ (figure t).2 ≠ (figure (!t)).2) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «caleb-b-hesron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 46).take 5 = ["אלא", "בתחילה", "חלאה", "ולבסוף", "נערה"]) ∧
    (figure t = ("מרים", "נערה") ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoDescriptionsOfMiriam
