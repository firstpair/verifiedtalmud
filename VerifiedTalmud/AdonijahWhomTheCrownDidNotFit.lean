import VerifiedTalmud.Catalog
/-! 44a:18–19. The first flag marks his claim to the kingship, the second that the crown fitted him; it did not. The first flag marks removed spleens, the second carved soles. -/
namespace Talmud.AdonijahWhomTheCrownDidNotFit
open Catalog

def paragraph18 : List String := ["(מלכים", "א", "א,", "ה)", "ואדניה", "בן", "חגית", "מתנשא", "לאמר", "אני", "אמלוך", "אמר", "רב", "יהודה", "אמר", "רב", "שמתנשא", "להולמו", "ולא", "הולמתו"]
def paragraph19 : List String := ["(מלכים", "א", "א,", "ה)", "ויעש", "לו", "רכב", "ופרשים", "וחמשים", "איש", "רצים", "לפניו", "מאי", "רבותייהו", "תנא", "כולם", "נטולי", "טחול", "וחקוקי", "כפות", "הרגלים", "היו:"]

def words : List String := paragraph18 ++ paragraph19
abbrev crownFits (claimsKingship crownFitsHim : Bool) := claimsKingship && crownFitsHim
abbrev runnersRemarkable (spleenRemoved solesCarved : Bool) := spleenRemoved && solesCarved

def inPassage (p : Person) : Bool :=
  if p = «adoniah» then decide ((words.drop 4).take 3 = ["ואדניה", "בן", "חגית"]) else
  if p = «haggith» then decide ((words.drop 5).take 3 = ["בן", "חגית", "מתנשא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 13).take 4 = ["יהודה", "אמר", "רב", "שמתנשא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «adoniah» = true ∧
     inPassage «haggith» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 4 = ["שמתנשא", "להולמו", "ולא", "הולמתו"]) ∧
    (crownFits true false = false ∧ crownFits true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «adoniah» = true ∧
     inPassage «haggith» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 6 = ["כולם", "נטולי", "טחול", "וחקוקי", "כפות", "הרגלים"]) ∧
    (runnersRemarkable true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AdonijahWhomTheCrownDidNotFit
