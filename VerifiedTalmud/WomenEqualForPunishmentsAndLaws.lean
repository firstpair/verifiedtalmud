import VerifiedTalmud.Catalog
/-! 15a:3–5. The Mishnah says so; the Gemara seeks a verse. The flags mark punishments and civil laws, the number counts sources. Rav Yehuda in Rav’s name, like the school of Rabbi Ishmael: women equal men for all punishments; the school of Rabbi Elazar (not named, the abbreviation is ambiguous) derives civil laws from “before them”. -/
namespace Talmud.WomenEqualForPunishmentsAndLaws
open Catalog

def paragraph3 : List String := ["והנשים", "בכלל", "הנזק", "מנהני", "מילי"]
def paragraph4 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "וכן", "תנא", "דבי", "ר'", "ישמעאל", "אמר", "קרא", "(במדבר", "ה,", "ו)", "איש", "או", "אשה", "כי", "יעשו", "מכל", "חטאת", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשין", "שבתורה"]
def paragraph5 : List String := ["דבי", "רבי", "אלעזר", "תנא", "(שמות", "כא,", "א)", "ואלה", "המשפטים", "אשר", "תשים", "לפניהם", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "דינין", "שבתורה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev covered (punishments civilLaws : Bool) (sources : Nat) : Bool := (punishments || civilLaws) && decide (1 ≤ sources)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 14).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 3 = ["והנשים", "בכלל", "הנזק"]) ∧
    (covered p true 1 = true ∧ covered false false 2 = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 7 = ["השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשין", "שבתורה"]) ∧
    (covered true c 1 = true ∧ covered p c 0 = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.WomenEqualForPunishmentsAndLaws
