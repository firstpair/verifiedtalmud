import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 56b:21–24. Rava says this tanna removes two items and brings in two others. Start from seven. Rabbi Yehuda names one, the next view adds one and the anonymous view adds one more. -/
namespace Talmud.ManassehSchoolSeven
open Catalog

def paragraph21 : List String := ["אלא", "אמר", "רבא", "האי", "תנא", "תנא", "דבי", "מנשה", "הוא", "דמפיק", "ד\"ך", "ועייל", "ס\"ך"]
def paragraph22 : List String := ["דתנא", "דבי", "מנשה", "שבע", "מצות", "נצטוו", "בני", "נח", "ע\"ז", "וגילוי", "עריות", "ושפיכות", "דמים", "גזל", "ואבר", "מן", "החי", "סירוס", "וכלאים"]
def paragraph23 : List String := ["רבי", "יהודה", "אומר", "אדם", "הראשון", "לא", "נצטווה", "אלא", "על", "ע\"ז", "בלבד", "שנאמר", "ויצו", "ה'", "אלהים", "על", "האדם", "רבי", "יהודה", "בן", "בתירה", "אומר", "אף", "על", "ברכת", "השם", "ויש", "אומרים", "אף", "על", "הדינים"]
def paragraph24 : List String := ["כמאן", "אזלא", "הא", "דאמר", "רב", "יהודה", "אמר", "רב", "אלהים", "אני", "לא", "תקללוני", "אלהים", "אני", "לא", "תמירוני", "אלהים", "אני", "יהא", "מוראי", "עליכם", "כמאן", "כיש", "אומרים"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["אמר", "רבא", "האי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 32).take 4 = ["רבי", "יהודה", "אומר", "אדם"]) else
  if p = «adam» then decide ((words.drop 35).take 2 = ["אדם", "הראשון"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 66).take 5 = ["דאמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 69).take 3 = ["אמר", "רב", "אלהים"]) else
  false


def participant (p : Person) : Bool :=
  if p = «school-of-menashe-sanhedrin» then decide ((paragraph22.drop 1).take 2 = ["דבי", "מנשה"]) else
  if p = «yehuda-ben-beteira-unspecified» then decide ((paragraph23.drop 17).take 4 = ["רבי", "יהודה", "בן", "בתירה"]) else
  false

theorem textualCase (n : Nat) :
    (participant «school-of-menashe-sanhedrin» = true ∧
     participant «yehuda-ben-beteira-unspecified» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «adam» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 5 = ["שבע", "מצות", "נצטוו", "בני", "נח"] ∧
     (words.drop 30).take 2 = ["סירוס", "וכלאים"]) ∧
    (n = 7 → n - 2 + 2 = 7)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y b o : Nat) :
    (participant «school-of-menashe-sanhedrin» = true ∧
     participant «yehuda-ben-beteira-unspecified» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «adam» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 6 = ["אדם", "הראשון", "לא", "נצטווה", "אלא", "על"] ∧
     (words.drop 54).take 4 = ["אף", "על", "ברכת", "השם"] ∧
     (words.drop 58).take 4 = ["ויש", "אומרים", "אף", "על"]) ∧
    (y = 1 → b = y + 1 → o = b + 1 → o = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ManassehSchoolSeven
