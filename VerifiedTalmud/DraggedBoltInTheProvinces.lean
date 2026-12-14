import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 126a:2–4. The first flag marks Rabbi Yehuda’s view, the second the Temple, the third a bolt tied and hanging from the door. A dragged bolt is used in the Temple but not in the provinces. Rabbi Yirmeya proposes the parallel; Rabba bar bar Ḥana reports it from Rabbi Yoḥanan. He permits the tied bolt even in the provinces and a bolt merely set down in the Temple. Rabbi Yehoshua bar Abba in Ulla’s name names the Tanna of the dragged bolt, written ר"א (Rabbi Eliezer in the English; the abbreviation is not resolved here). Rabbi Yehuda is the Tanna of the mishna. -/
namespace Talmud.DraggedBoltInTheProvinces
open Catalog

def paragraph2 : List String := ["א\"ל", "ר'", "ירמיה", "ולימא", "מר", "בין", "תלוי", "ובין", "שאינו", "תלוי", "והוא", "שקשור", "דאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "כמחלוקת", "כאן", "כך", "מחלוקת", "בנגר", "הנגרר", "דתנן", "נגר", "הנגרר", "נועלין", "בו", "במקדש", "אבל", "לא", "במדינה", "והמונח", "כאן", "וכאן", "אסור", "ר'", "יהודה", "אומר", "המונח", "במקדש", "והנגרר", "במדינה"]
def paragraph3 : List String := ["ותניא", "איזהו", "נגר", "הנגרר", "שנועלין", "בו", "במקדש", "אבל", "לא", "במדינה", "כל", "שקשור", "ותלוי", "וראשו", "מגיע", "לארץ", "ר'", "יהודה", "אומר", "זה", "אף", "במדינה", "מותר", "אלא", "איזהו", "שבמדינה", "אסור", "כל", "שאינו", "לא", "קשור", "ולא", "תלוי", "ושומטו", "ומניחו", "בקרן", "זוית"]
def paragraph4 : List String := ["ואמר", "רבי", "יהושע", "בר", "אבא", "משמיה", "דעולא", "מאן", "תנא", "נגר", "הנגרר", "ר\"א", "היא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayLock (byYehuda inTemple tiedAndHanging : Bool) : Bool := if byYehuda then inTemple || tiedAndHanging else inTemple && tiedAndHanging

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["ר'", "ירמיה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 13).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 38).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «rabbi-yehoshua-b-abba» then decide ((words.drop 83).take 4 = ["רבי", "יהושע", "בר", "אבא"]) else
  if p = «ulla» then decide ((words.drop 87).take 2 = ["משמיה", "דעולא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-abba» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 26).take 8 = ["נגר", "הנגרר", "נועלין", "בו", "במקדש", "אבל", "לא", "במדינה"]) ∧
    (mayLock false t true = t ∧ mayLock false t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-abba» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 64).take 4 = ["זה", "אף", "במדינה", "מותר"]) ∧
    (mayLock true f true = true ∧ mayLock true t false = t) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

end Talmud.DraggedBoltInTheProvinces
