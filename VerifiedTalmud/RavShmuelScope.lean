import VerifiedTalmud.Catalog
/-! 58b:1–2. Use the proposed contrast before the Gemara returns to Rav. The flag indicates an effect explicitly specified in the passage. Even a list of arbitrary length cannot distinguish the positions if every tested effect is specified. -/
namespace Talmud.RavShmuelScope
open Catalog

def paragraph1 : List String := ["שומרת", "יבם", "קרית", "לה", "אשתו", "מעליא", "היא", "דהא", "אמר", "רב", "קנה", "לכל", "כשמואל", "דאמר", "לא", "קנה", "אלא", "לדברים", "האמורים", "בפרשה"]
def paragraph2 : List String := ["מידי", "הוא", "טעמא", "אלא", "לרב", "הא", "אמר", "רב", "קנה", "לכל", "הכא", "במאי", "עסקינן", "כגון", "דעבד", "בה", "מאמר", "וב\"ש", "היא", "דאמרי", "מאמר", "קונה", "קנין", "גמור"]

def words : List String := paragraph1 ++ paragraph2
def covers (p : Person) (specified : Bool) := p = «rav» ∨ specified = true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["כשמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["אמר", "רב", "קנה", "לכל"] ∧
     (words.drop 12).take 8 = ["כשמואל", "דאמר", "לא", "קנה", "אלא", "לדברים", "האמורים", "בפרשה"]) ∧
    ((covers «rav» s ↔ covers «shmuel-(amora)» s) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [covers] <;> decide

theorem consequence (casesList : List Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 6 = ["לא", "קנה", "אלא", "לדברים", "האמורים", "בפרשה"] ∧
     (words.drop 25).take 5 = ["הא", "אמר", "רב", "קנה", "לכל"]) ∧
    ((∀ s ∈ casesList, s = true) → ∀ s ∈ casesList, (covers «rav» s ↔ covers «shmuel-(amora)» s)) := by
  refine ⟨by decide, ?_⟩
  intro h s hs
  simp [covers, h s hs]

end Talmud.RavShmuelScope
