import VerifiedTalmud.Catalog
/-! 82a:2–5. The flags say the teacher is a bachelor and that the teacher is a woman. Neither may teach young children; the reason given is the children’s mothers or fathers who come by. The Rabbi Elazar of the mishna is not linked, the catalog having several. Rabbi Yehuda forbids a bachelor to herd animals; the Sages answer that Jews are not suspected of such sins, so they permit it. -/
namespace Talmud.BachelorsAsTeachersAndHerdsmen
open Catalog

def paragraph2 : List String := ["מתני׳", "לא", "ילמד", "אדם", "רווק", "סופרים", "ולא", "תלמד", "אשה", "סופרים", "רבי", "אלעזר", "אומר", "אף", "מי", "שאין", "לו", "אשה", "לא", "ילמד", "סופרים", "ר'", "יהודה", "אומר", "לא", "ירעה", "רווק", "בהמה", "ולא", "יישנו", "שני", "רווקין", "בטלית", "אחת", "וחכמים", "מתירים"]
def paragraph3 : List String := ["גמ׳", "מאי", "טעמא", "אילימא", "משום", "ינוקי", "והתניא", "אמרו", "לו", "לר'", "יהודה", "לא", "נחשדו", "ישראל", "על", "משכב", "זכור", "ולא", "על", "הבהמה", "אלא", "רווק", "משום", "אמהתא", "דינוקי", "אשה", "משום", "אבהתא", "דינוקי"]
def paragraph4 : List String := ["ר'", "אלעזר", "אומר", "אף", "מי", "שאין", "כו'", "איבעיא", "להו", "מי", "שאין", "לו", "אשה", "כלל", "או", "דלמא", "בשאינה", "שרויה", "אצלו", "תא", "שמע", "אף", "מי", "שיש", "לו", "ואינה", "שרויה", "אצלו", "לא", "ילמד", "סופרים"]
def paragraph5 : List String := ["ר'", "יהודה", "אומר", "לא", "ירעה", "כו'", "תניא", "אמרו", "לו", "לרבי", "יהודה", "לא", "נחשדו", "ישראל", "על", "משכב", "זכור", "ולא", "על", "הבהמה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayTeach (bachelor woman : Bool) : Bool := !bachelor && !woman
abbrev mayHerd (bachelor yehudaView : Bool) : Bool := !bachelor || !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (b w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 9 = ["לא", "ילמד", "אדם", "רווק", "סופרים", "ולא", "תלמד", "אשה", "סופרים"]) ∧
    (mayTeach true w = false ∧ mayTeach b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 9 = ["לא", "נחשדו", "ישראל", "על", "משכב", "זכור", "ולא", "על", "הבהמה"]) ∧
    (mayHerd true false = true ∧ mayHerd true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BachelorsAsTeachersAndHerdsmen
