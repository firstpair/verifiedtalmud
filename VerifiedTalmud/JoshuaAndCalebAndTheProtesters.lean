import VerifiedTalmud.Catalog
/-! 118b:5–7. The first flag follows the Sage who juxtaposes them, the second marks a protester of Korah’s assembly. Zelophehad’s daughters claim he was in none of these groups. Only those of Korah’s assembly, answering Rav Pappa’s question. -/
namespace Talmud.JoshuaAndCalebAndTheProtesters
open Catalog

def paragraph5 : List String := ["דתניא", "(במדבר", "כז,", "ג)", "אבינו", "מת", "במדבר", "זה", "צלפחד", "והוא", "לא", "היה", "בתוך", "העדה", "זה", "עדת", "מרגלים", "הנועדים", "על", "ה'", "אלו", "מתלוננים", "בעדת", "קרח", "כמשמעו"]
def paragraph6 : List String := ["מר", "מקיש", "מתלוננים", "למרגלים", "ומר", "לא", "מקיש", "מתלוננים", "למרגלים"]
def paragraph7 : List String := ["וא\"ל", "רב", "פפא", "לאביי", "ולמאן", "דמקיש", "מתלוננים", "למרגלים", "איכפול", "יהושע", "וכלב", "וירתו", "לכולה", "א\"י", "א\"ל", "מתלוננים", "שבעדת", "קרח", "קאמרינן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev inheritShare (juxtaposes inKorahsAssembly : Bool) := juxtaposes && inKorahsAssembly

def inPassage (p : Person) : Bool :=
  if p = «zelophehad» then decide ((words.drop 7).take 2 = ["זה", "צלפחד"]) else
  if p = «korach» then decide ((words.drop 23).take 2 = ["קרח", "כמשמעו"]) else
  if p = «joshua» then decide ((words.drop 43).take 2 = ["יהושע", "וכלב"]) else
  if p = «caleb» then decide ((words.drop 43).take 2 = ["יהושע", "וכלב"]) else
  if p = «rav-pappa» then decide ((words.drop 35).take 4 = ["רב", "פפא", "לאביי", "ולמאן"]) else
  if p = «abaye» then decide ((words.drop 37).take 2 = ["לאביי", "ולמאן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «zelophehad» = true ∧
     inPassage «korach» = true ∧
     inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 29).take 5 = ["ומר", "לא", "מקיש", "מתלוננים", "למרגלים"]) ∧
    (inheritShare false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «zelophehad» = true ∧
     inPassage «korach» = true ∧
     inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 49).take 4 = ["מתלוננים", "שבעדת", "קרח", "קאמרינן"]) ∧
    (inheritShare true true = true ∧ inheritShare true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JoshuaAndCalebAndTheProtesters
