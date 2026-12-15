import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:19–20. The first flag says “upon their shoulders” already implies that they bore the vessels, the second that the verse adds “yisa’u”. A word that adds nothing to the plain sense is expounded, so here it means song; without the redundancy there is nothing to expound. Moses spoke and God answered him “with a voice”, read as an answer in song. The first flag says Moses speaks, the second that the answer comes with a voice; both are in the verse. -/
namespace Talmud.LeviteSongFromTheSinaiVoice
open Catalog

def paragraph19 : List String := ["ותנא", "מייתי", "לה", "מהכא", "(במדבר", "ז,", "ט)", "ולבני", "קהת", "לא", "נתן", "כי", "עבודת", "הקדש", "עליהם", "בכתף", "ישאו", "ממשמע", "שנאמר", "בכתף", "איני", "יודע", "שישאו", "מה", "ת\"ל", "ישאו", "אין", "ישאו", "אלא", "לשון", "שירה", "וכן", "הוא", "אומר", "(תהלים", "פא,", "ג)", "שאו", "זמרה", "ותנו", "תוף", "ואומר", "ישאו", "קולם", "ירונו", "וגו'"]
def paragraph20 : List String := ["חנניא", "בן", "אחי", "רבי", "יהושע", "אמר", "מהכא", "(שמות", "יט,", "יט)", "משה", "ידבר", "והאלהים", "יעננו", "בקול"]

def words : List String := paragraph19 ++ paragraph20
abbrev expoundedAsSong (alreadyImplied extraWord : Bool) : Bool := alreadyImplied && extraWord
abbrev answeredInSong (moshesSpeech godsVoice : Bool) : Bool := moshesSpeech && godsVoice

def inPassage (p : Person) : Bool :=
  if p = «hananyah-nephew-of-rabbi-yehoshua» then decide ((words.drop 46).take 5 = ["חנניא", "בן", "אחי", "רבי", "יהושע"]) else
  if p = «moses» then decide ((words.drop 56).take 2 = ["משה", "ידבר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «moses» = true ∧
     (words.drop 26).take 5 = ["אין", "ישאו", "אלא", "לשון", "שירה"]) ∧
    (expoundedAsSong true true = true ∧ expoundedAsSong false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «moses» = true ∧
     (words.drop 56).take 5 = ["משה", "ידבר", "והאלהים", "יעננו", "בקול"]) ∧
    (answeredInSong true true = true ∧ answeredInSong m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LeviteSongFromTheSinaiVoice
