import VerifiedTalmud.Catalog
/-! 38b:14–15. The first flag marks a forewarned ox, the second Rabbi Meir’s fine imposed so that Jews would not assimilate with them. Were Rabbi Meir fining their money, the seducer of a Samaritan girl should likewise be spared the fine owed to her; yet the mishna awards it. -/
namespace Talmud.FineOnTheSamaritans
open Catalog

def paragraph14 : List String := ["א\"ר", "אבהו", "קנס", "הוא", "שקנס", "ר\"מ", "בממונם", "שלא", "יטמעו", "בהם"]
def paragraph15 : List String := ["מתיב", "רבי", "זירא", "ואלו", "נערות", "שיש", "להם", "קנס", "הבא", "על", "הממזרת", "ועל", "הנתינה", "ועל", "הכותית", "ואי", "ס\"ד", "קנס", "ר'", "מאיר", "בממונם", "ה\"נ", "נקנוס", "כדי", "שלא", "יטמעו", "בהן"]

def words : List String := paragraph14 ++ paragraph15
abbrev paysFull (forewarned meirFine : Bool) := forewarned || meirFine
abbrev seducerPaysFine (samaritanGirl fineAgainstThem : Bool) := !(samaritanGirl && fineAgainstThem)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «rav-zera» then decide ((words.drop 11).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-meir» then decide ((words.drop 28).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 8 = ["קנס", "הוא", "שקנס", "ר\"מ", "בממונם", "שלא", "יטמעו", "בהם"]) ∧
    (paysFull false true = true ∧ paysFull false false = false ∧ paysFull true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 7 = ["הבא", "על", "הממזרת", "ועל", "הנתינה", "ועל", "הכותית"]) ∧
    (seducerPaysFine true true = false ∧ seducerPaysFine true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FineOnTheSamaritans
