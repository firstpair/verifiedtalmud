import VerifiedTalmud.Catalog
/-! 22b:8–9. The flags mark a divorce case and a husband she would face. Rava: of a divorce the husband can contradict her, of a death no one can. The flags mark a claim before the husband and witnesses who support her. Rav Hamnuna’s presumption says she would not; with supporting witnesses she would. Rav Hamnuna is not linked: the catalog has two. -/
namespace Talmud.WitnessesOnDivorceAndDeath
open Catalog

def paragraph8 : List String := ["רבא", "אמר", "לעולם", "תרי", "ותרי", "נינהו", "וראה", "ר'", "יוחנן", "דבריו", "של", "ר'", "מנחם", "בר", "יוסי", "בגרושין", "ולא", "ראה", "במיתה", "מ\"ט", "מיתה", "אינה", "יכולה", "מכחשתו", "גרושין", "יכולה", "מכחשתו"]
def paragraph9 : List String := ["ומי", "חציפה", "כולי", "האי", "והאמר", "רב", "המנונא", "האשה", "שאמרה", "לבעלה", "גרשתני", "נאמנת", "חזקה", "אין", "אשה", "מעיזה", "פניה", "בפני", "בעלה", "הני", "מילי", "היכא", "דליכא", "עדים", "דקא", "מסייעי", "לה", "אבל", "היכא", "דאיכא", "עדים", "דקא", "מסייעי", "לה", "מעיזה", "ומעיזה"]

def words : List String := paragraph8 ++ paragraph9
abbrev followsMenahem (divorceCase canFaceHusband : Bool) := divorceCase && canFaceHusband
abbrev daresLie (beforeHusband witnessesSupport : Bool) := !beforeHusband || witnessesSupport

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["יוחנן", "דבריו"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 12).take 3 = ["מנחם", "בר", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 20).take 7 = ["מיתה", "אינה", "יכולה", "מכחשתו", "גרושין", "יכולה", "מכחשתו"]) ∧
    (followsMenahem true true = true ∧ followsMenahem false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 39).take 7 = ["חזקה", "אין", "אשה", "מעיזה", "פניה", "בפני", "בעלה"]) ∧
    (daresLie true false = false ∧ daresLie true true = true ∧ daresLie false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WitnessesOnDivorceAndDeath
