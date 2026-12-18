import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 38a:5–6. The flags mark Rabbi Levi’s view and that the days were fit for a major zava. On his view the birth purifies only such days. Code 2 is a major zava (three days), 1 a minor zava (one or two days). Rav’s view extends the purification to days fit for a minor zava. Abba Shaul, the Amora who transmits it, is left unnamed because the catalog’s Abba Shaul is the Tanna. -/
namespace Talmud.BirthPurifiesWhichZavaDays
open Catalog

def paragraph5 : List String := ["לישנא", "אחרינא", "אמרי", "א\"ר", "לוי", "אין", "הולד", "מטהר", "אלא", "ימים", "הראויין", "להיות", "בהן", "זבה", "גדולה", "מ\"ט", "(ויקרא", "טו,", "כה)", "דמה", "ימים", "רבים", "כתיב"]
def paragraph6 : List String := ["אבא", "שאול", "משמיה", "דרב", "אמר", "אפילו", "ימים", "הראויין", "להיות", "בהן", "זבה", "קטנה", "מ\"ט", "ימי", "וכל", "ימי", "התם", "כתיבי"]

def words : List String := paragraph5 ++ paragraph6
abbrev zavaKind (days : Nat) : Nat := if days ≥ 3 then 2 else if days ≥ 1 then 1 else 0
abbrev birthPurifies (leviView majorZavaDays : Bool) : Bool := !leviView || majorZavaDays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 4).take 1 = ["לוי"]) else
  if p = «rav» then decide ((words.drop 26).take 1 = ["דרב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «abba-shaul-niddah-38a» then decide ((paragraph6.drop 0).take 3 = ["אבא", "שאול", "משמיה"]) else
  false

theorem textualCase (l m : Bool) :
    (participant «abba-shaul-niddah-38a» = true) ∧
    ((inPassage «rabbi-levi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 10 = ["אין", "הולד", "מטהר", "אלא", "ימים", "הראויין", "להיות", "בהן", "זבה", "גדולה"]) ∧
    (birthPurifies l m = true ↔ l = false ∨ m = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

theorem consequence  :
    (participant «abba-shaul-niddah-38a» = true) ∧
    ((inPassage «rabbi-levi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 7 = ["אפילו", "ימים", "הראויין", "להיות", "בהן", "זבה", "קטנה"]) ∧
    (zavaKind 3 = 2 ∧ zavaKind 1 = 1 ∧ zavaKind 2 = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirthPurifiesWhichZavaDays
