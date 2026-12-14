import VerifiedTalmud.Catalog
/-! 53a:5–7. A true flag marks a woman who examined herself. Rabbi Yehuda ben Agra has no catalog entry. The flags mark an examination in the twilight of Rabbi Yehuda and in that of Rabbi Yosei. She is concerned when she examined in neither and not when she examined in Rabbi Yehuda’s alone. -/
namespace Talmud.TwilightExaminations
open Catalog

def paragraph5 : List String := ["אמר", "רבי", "נראין", "דברי", "רבי", "יהודה", "בן", "אגרא", "כשלא", "בדקה", "מאי", "לא", "בדקה"]
def paragraph6 : List String := ["אילימא", "דבדקה", "בדרבי", "יהודה", "ולא", "בדקה", "בדרבי", "יוסי", "מכלל", "דרבי", "יהודה", "סבר", "אע\"ג", "דבדקה", "בתרוייהו", "חיישא", "הא", "בדקה"]
def paragraph7 : List String := ["אלא", "פשיטא", "דלא", "בדקה", "לא", "בדרבי", "יהודה", "ולא", "בדרבי", "יוסי", "אבל", "בדקה", "בדר'", "יהודה", "ולא", "בדקה", "בדר'", "יוסי", "לא", "חיישא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev favoured (examined : Bool) := !examined
abbrev concerned (inYehudaTwilight inYoseTwilight : Bool) := !inYehudaTwilight

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "נראין"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["בדרבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 2 = ["בדרבי", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 8 = ["נראין", "דברי", "רבי", "יהודה", "בן", "אגרא", "כשלא", "בדקה"]) ∧
    (favoured c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 8 = ["דלא", "בדקה", "לא", "בדרבי", "יהודה", "ולא", "בדרבי", "יוסי"]) ∧
    (concerned false false = true ∧ concerned true false = false ∧ concerned false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TwilightExaminations
