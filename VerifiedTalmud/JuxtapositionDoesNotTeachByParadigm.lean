import VerifiedTalmud.Catalog
/-! 50a:2–3. The flags mark that a matter learned by juxtaposition could teach by paradigm and that the sin offering is available as a paradigm. If it could, the verse requiring the guilt offering in the north would be redundant; since the Torah wrote it, it cannot. The flags mark a feature of the source offering and its absence in the guilt offering. A burnt offering is wholly burnt and a sin offering atones for those liable to karet, so each paradigm is refuted. -/
namespace Talmud.JuxtapositionDoesNotTeachByParadigm
open Catalog

def paragraph2 : List String := ["דבר", "הלמד", "בהיקש", "מהו", "שילמד", "בבנין", "אב", "אמר", "רבי", "ירמיה", "לא", "לכתוב", "צפונה", "באשם", "ותיתי", "מבנין", "אב", "מחטאת", "למאי", "הלכתא", "כתביה", "לאו", "למימרא", "דדבר", "הלמד", "בהיקש", "אין", "חוזר", "ומלמד", "בבנין", "אב"]
def paragraph3 : List String := ["וליטעמיך", "תיתי", "מבנין", "אב", "מעולה", "מאי", "טעמא", "לא", "אתי", "משום", "דאיכא", "למיפרך", "מה", "לעולה", "שכן", "כליל", "חטאת", "נמי", "איכא", "למיפרך", "מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות"]

def words : List String := paragraph2 ++ paragraph3
abbrev verseRedundant (hekeshTeaches paradigmAvailable : Bool) : Bool := hekeshTeaches && paradigmAvailable
abbrev paradigmFails (sourceFeature targetLacks : Bool) : Bool := sourceFeature && targetLacks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 8).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 10).take 8 = ["לא", "לכתוב", "צפונה", "באשם", "ותיתי", "מבנין", "אב", "מחטאת"]) ∧
    (verseRedundant true true = true ∧ verseRedundant false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 43).take 4 = ["מה", "לעולה", "שכן", "כליל"]) ∧
    (paradigmFails true true = true ∧ paradigmFails false t = false ∧ paradigmFails s false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.JuxtapositionDoesNotTeachByParadigm
