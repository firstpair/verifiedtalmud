import VerifiedTalmud.Catalog
/-! 20a:4–5. The first flag marks Rabbi Eliezer’s view (otherwise the first tanna), the second a large mat. Rav Pappa says all agree that a small mat made without designation is for lying on; they disagree only about a large one, which the first tanna presumes is for roofing and Rabbi Eliezer presumes is also for lying on. Plain Rabbi Eliezer of the mishna is taken to be Rabbi Eliezer ben Hyrcanus. The first flag marks Rabbi Eliezer’s view, the second that the mat was made expressly for roofing. Rav Pappa reads “made for lying on” in Rabbi Eliezer’s words as saying that an undesignated mat is also for lying on until one makes it for roofing; the first tanna’s view of a large mat is modeled as fit in any case. -/
namespace Talmud.LargeMatPresumedForRoofing
open Catalog

def paragraph4 : List String := ["אלא", "אמר", "רב", "פפא", "בקטנה", "כולי", "עלמא", "לא", "פליגי", "דסתמא", "לשכיבה", "כי", "פליגי", "בגדולה", "ת\"ק", "סבר", "סתם", "גדולה", "לסיכוך", "ורבי", "אליעזר", "סבר", "סתם", "גדולה", "נמי", "לשכיבה"]
def paragraph5 : List String := ["ומאי", "עשאה", "לשכיבה", "דקאמר", "הכי", "קאמר", "סתם", "עשייתה", "נמי", "לשכיבה", "עד", "דעביד", "לסיכוך"]

def words : List String := paragraph4 ++ paragraph5
abbrev presumedForLying (eliezer large : Bool) := !large || eliezer
abbrev fitForRoofing (eliezer madeForRoofing : Bool) := !eliezer || madeForRoofing

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 7 = ["בקטנה", "כולי", "עלמא", "לא", "פליגי", "דסתמא", "לשכיבה"]) ∧
    (presumedForLying e false = true ∧ presumedForLying false true = false ∧ presumedForLying true true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 7 = ["סתם", "עשייתה", "נמי", "לשכיבה", "עד", "דעביד", "לסיכוך"]) ∧
    (fitForRoofing true false = false ∧ fitForRoofing true true = true ∧ fitForRoofing false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LargeMatPresumedForRoofing
