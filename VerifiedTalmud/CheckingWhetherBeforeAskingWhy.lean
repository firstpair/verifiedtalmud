import VerifiedTalmud.Catalog
/-! 55a:1. The speaker suspends judgment. Use separate flags for having checked and for the actual occurrence, so lack of knowledge is not a negative answer. The first referral is to Tanḥum bar Ḥanilai. The second occurrence of the preposition introduces his association with Rabbi Yehoshua ben Levi. -/
namespace Talmud.CheckingWhetherBeforeAskingWhy
open Catalog

def words : List String := ["נאמר", "בהם", "טוב", "אמר", "לו", "עד", "שאתה", "שואלני", "למה", "נאמר", "בהם", "טוב", "שאלני", "אם", "נאמר", "בהן", "טוב", "אם", "לאו", "שאיני", "יודע", "אם", "נאמר", "בהן", "טוב", "אם", "לאו", "כלך", "אצל", "ר'", "תנחום", "בר", "חנילאי", "שהיה", "רגיל", "אצל", "ר'", "יהושע", "בן", "לוי", "שהיה", "בקי", "באגדה"]

abbrev ready75 (checked occurs : Bool) := checked && occurs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum-b-chanilai» then decide ((words.drop 30).take 3 = ["תנחום", "בר", "חנילאי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 37).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-tanchum-b-chanilai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 14 = ["עד", "שאתה", "שואלני", "למה", "נאמר", "בהם", "טוב", "שאלני", "אם", "נאמר", "בהן", "טוב", "אם", "לאו"] ∧
     (words.drop 19).take 8 = ["שאיני", "יודע", "אם", "נאמר", "בהן", "טוב", "אם", "לאו"]) ∧
    (ready75 false b = false ∧ ready75 true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-tanchum-b-chanilai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 27).take 16 = ["כלך", "אצל", "ר'", "תנחום", "בר", "חנילאי", "שהיה", "רגיל", "אצל", "ר'", "יהושע", "בן", "לוי", "שהיה", "בקי", "באגדה"]) ∧
    (words.count "אצל" = 2 ∧ words.idxOf "תנחום" < words.idxOf "רגיל" ∧ words.idxOf "רגיל" < words.idxOf "יהושע" ∧ words.getLast? = some "באגדה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CheckingWhetherBeforeAskingWhy
