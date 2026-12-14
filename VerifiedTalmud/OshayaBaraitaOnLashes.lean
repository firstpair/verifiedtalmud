import VerifiedTalmud.Catalog
/-! 141b:1–3. The flags mark that the baraita was taught in their schools and that it is corrupt. A baraita from outside them is treated as corrupt and is no basis for an objection. The flags mark a prohibition, its link to a positive command, and Rabbi Yehuda’s view. Rabbi Yehuda flogs for the forgotten sheaf and pe’a although each prohibition is linked to a positive command. -/
namespace Talmud.OshayaBaraitaOnLashes
open Catalog

def paragraph1 : List String := ["רבי", "חייא", "ובי", "רבי", "אושעיא", "משבשתא", "היא", "ולא", "תותבו", "מינה", "בי", "מדרשא", "דלמא", "אינה", "בכלל", "מלקות", "ארבעים", "תניא"]
def paragraph2 : List String := ["ת\"ש", "דתני", "ר'", "אושעיא", "ור'", "חייא", "(דברים", "כד,", "יט)", "לא", "תשוב", "ושב", "(ויקרא", "יט,", "ט)", "לא", "תכלה", "וכלה", "ישנן", "בכלל", "מלקות", "ארבעים", "דברי", "רבי", "יהודה"]
def paragraph3 : List String := ["שמע", "מינה", "טעמיה", "דרבי", "יהודה", "משום", "דקסבר", "לאו", "שניתק", "לעשה", "לוקין", "עליו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev canObject (taughtInTheirSchool corrupted : Bool) : Bool := taughtInTheirSchool && !corrupted
abbrev flogged (negative linkedPositive judahView : Bool) : Bool := negative && (!linkedPositive || judahView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 3 = ["רבי", "חייא", "ובי"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 2).take 4 = ["ובי", "רבי", "אושעיא", "משבשתא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 40).take 3 = ["דברי", "רבי", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 7 = ["משבשתא", "היא", "ולא", "תותבו", "מינה", "בי", "מדרשא"]) ∧
    (canObject false c = false ∧ canObject true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 7 = ["ישנן", "בכלל", "מלקות", "ארבעים", "דברי", "רבי", "יהודה"]) ∧
    (flogged true true true = true ∧ flogged true true false = false ∧ flogged true false j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.OshayaBaraitaOnLashes
