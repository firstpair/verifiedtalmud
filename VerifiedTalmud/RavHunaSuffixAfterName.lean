import VerifiedTalmud.Catalog
/-! 35b:6–7. The first Tanna: whatever is attached, before or after, may be erased. The first flag says the letters are a prefix, the second takes the view of the Others. The Others say a suffix may not be erased, since the name has already sanctified it; Rav Huna rules as they do. A prefix remains erasable. -/
namespace Talmud.RavHunaSuffixAfterName
open Catalog

def paragraph6 : List String := ["ת\"ר", "כל", "הטפל", "לשם", "בין", "מלפניו", "ובין", "מלאחריו", "ה\"ז", "נמחק", "לפניו", "כיצד", "ליי'", "ל'", "נמחק", "ביי'", "ב'", "נמחק", "ויי'", "ו'", "נמחק", "מיי'", "מ'", "נמחק", "(תהלים", "קמד,", "טו)", "שיי'", "ש'", "נמחק", "היי'", "ה'", "נמחק", "כיי'", "כ'", "נמחק"]
def paragraph7 : List String := ["לאחריו", "כיצד", "אלהינו", "נ\"ו", "נמחק", "אלהיהם", "ה\"ם", "נמחק", "אלהיכם", "כ\"ם", "נמחק", "אחרים", "אומרים", "לאחריו", "אינו", "נמחק", "שכבר", "קדשו", "השם", "אמר", "רב", "הונא", "הלכה", "כאחרים"]

def words : List String := paragraph6 ++ paragraph7
abbrev erasable (isPrefix acherimView : Bool) : Bool := isPrefix || !acherimView

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 55).take 4 = ["אמר", "רב", "הונא", "הלכה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 1).take 7 = ["כל", "הטפל", "לשם", "בין", "מלפניו", "ובין", "מלאחריו"]) ∧
    (erasable true a = true ∧ erasable false false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 55).take 5 = ["אמר", "רב", "הונא", "הלכה", "כאחרים"]) ∧
    (erasable false true = false ∧ erasable true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavHunaSuffixAfterName
