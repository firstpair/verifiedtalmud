import VerifiedTalmud.Catalog
/-! 21b:4–5. The flags mark that he sought it and that it fit him. Each runner had one spleen removed and two soles hollowed. -/
namespace Talmud.AdonijahAndHisRunners
open Catalog

def paragraph4 : List String := ["(מלכים", "א", "א,", "ה)", "ואדניה", "בן", "חגית", "מתנשא", "לאמר", "אני", "אמלוך", "אמר", "רב", "יהודה", "אמר", "רב", "מלמד", "שביקש", "להולמו", "ולא", "הולמתו"]
def paragraph5 : List String := ["(מלכים", "א", "א,", "ה)", "ויעש", "לו", "רכב", "ופרשים", "וחמשים", "איש", "רצים", "לפניו", "מאי", "רבותא", "אמר", "רב", "יהודה", "אמר", "רב", "כולן", "נטולי", "טחול", "וחקוקי", "כפות", "רגלים", "היו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev fitted (sought fitHim : Bool) := sought && fitHim

def inPassage (p : Person) : Bool :=
  if p = «adoniah» then decide ((words.drop 4).take 3 = ["ואדניה", "בן", "חגית"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 14).take 3 = ["אמר", "רב", "מלמד"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «adoniah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 4 = ["שביקש", "להולמו", "ולא", "הולמתו"]) ∧
    (fitted s false = false ∧ (fitted s f = true ↔ (s = true ∧ f = true))) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (runners spleens soles : Nat) :
    (inPassage «adoniah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 40).take 6 = ["כולן", "נטולי", "טחול", "וחקוקי", "כפות", "רגלים"]) ∧
    (runners = 50 → spleens = runners → soles = 2 * runners → spleens + soles = 150) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AdonijahAndHisRunners
