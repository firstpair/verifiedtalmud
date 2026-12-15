import VerifiedTalmud.Catalog
/-! 59b:10–12. The flags mark descent from all of Isaac (Jacob’s line) and descent from Keturah. “Through Isaac”: not Ishmael; “in Isaac and not all of Isaac”: not Esau. Neither line is from Keturah. Same flags. Rabbi Yose bar Avin, or Rabbi Yose bar Hanina, includes them from “he has broken my covenant”. Rav Oshaya, who raised the objection, is left unnamed: the catalog lists “Rav Oshaya” as an alias of the Tanna Rabbi Oshaya while the Babylonian Rav Hoshaya has a separate entry. -/
namespace Talmud.IshmaelEsauAndKeturah
open Catalog

def paragraph10 : List String := ["אלא", "מעתה", "בני", "ישמעאל", "לחייבו", "(בראשית", "כא,", "יב)", "כי", "ביצחק", "יקרא", "לך", "זרע"]
def paragraph11 : List String := ["בני", "עשו", "לחייבו", "ביצחק", "ולא", "כל", "יצחק"]
def paragraph12 : List String := ["מתקיף", "לה", "רב", "אושעיא", "אלא", "מעתה", "בני", "קטורה", "לא", "לחייבו", "האמר", "ר'", "יוסי", "בר", "אבין", "ואיתימא", "ר'", "יוסי", "בר", "חנינא", "(בראשית", "יז,", "יד)", "את", "בריתי", "הפר", "לרבות", "בני", "קטורה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev obliged (fullIsaacLine keturahLine : Bool) : Bool := fullIsaacLine || keturahLine

def inPassage (p : Person) : Bool :=
  if p = «ishmael» then decide ((words.drop 2).take 3 = ["בני", "ישמעאל", "לחייבו"]) else
  if p = «isaac» then decide ((words.drop 16).take 4 = ["ביצחק", "ולא", "כל", "יצחק"]) else
  if p = «esau» then decide ((words.drop 13).take 3 = ["בני", "עשו", "לחייבו"]) else
  if p = «keturah» then decide ((words.drop 46).take 3 = ["לרבות", "בני", "קטורה"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 31).take 4 = ["ר'", "יוסי", "בר", "אבין"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 36).take 4 = ["ר'", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «ishmael» = true ∧
     inPassage «isaac» = true ∧
     inPassage «esau» = true ∧
     inPassage «keturah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 8).take 5 = ["כי", "ביצחק", "יקרא", "לך", "זרע"] ∧
     (words.drop 16).take 4 = ["ביצחק", "ולא", "כל", "יצחק"]) ∧
    (obliged false false = false ∧ obliged true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (i : Bool) :
    (inPassage «ishmael» = true ∧
     inPassage «isaac» = true ∧
     inPassage «esau» = true ∧
     inPassage «keturah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 43).take 6 = ["את", "בריתי", "הפר", "לרבות", "בני", "קטורה"]) ∧
    (obliged i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IshmaelEsauAndKeturah
