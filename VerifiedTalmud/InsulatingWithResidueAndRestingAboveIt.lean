import VerifiedTalmud.Catalog
/-! 47b:12. Rabbi Zeira speaks in the name of someone from Rabbi Yannai’s school. Prohibition over olive residue follows under either reading about which materials may surround a pot. Model the answer that the two residues alike are barred for direct insulation but only olive residue gives off rising heat. -/
namespace Talmud.InsulatingWithResidueAndRestingAboveIt
open Catalog

def words : List String := ["לעולם", "אימא", "לך", "לענין", "הטמנה", "דשומשמין", "נמי", "אסור", "לענין"]
def context47bp11 : List String := ["ת\"ש", "דאמר", "ר'", "זירא", "משום", "חד", "דבי", "ר'", "ינאי", "קופה", "שטמן", "בה", "אסור", "להניחה", "על", "גפת", "של", "זיתים", "ש\"מ", "של", "זיתים", "תנן"]
def context47bp10 : List String := ["גמ׳", "איבעיא", "להו", "גפת", "של", "זיתים", "תנן", "אבל", "דשומשמין", "שפיר", "דמי", "או", "דילמא", "דשומשמין", "תנן", "וכל", "שכן", "דזיתים"]
def context48ap1 : List String := ["אסוקי", "הבלא", "דזיתים", "מסקי", "הבלא", "דשומשמין", "לא", "מסקי", "הבלא"]


def restricted (sesameIncluded olive surrounding : Bool) :=
  olive || (surrounding && sesameIncluded)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context47bp11.drop 1).take 3 = ["דאמר", "ר'", "זירא"]) else
  if p = «rabbi-yannai» then decide ((context47bp11.drop 4).take 5 = ["משום", "חד", "דבי", "ר'", "ינאי"]) else
  false

theorem inferenceFails (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (context47bp10.drop 3).take 4 = ["גפת", "של", "זיתים", "תנן"] ∧
     (words.drop 0).take 8 = ["לעולם", "אימא", "לך", "לענין", "הטמנה", "דשומשמין", "נמי", "אסור"]) ∧
    (restricted false true d = restricted true true d ∧ restricted false false true ≠ restricted true false true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem risingHeat (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (context48ap1.drop 2).take 7 = ["דזיתים", "מסקי", "הבלא", "דשומשמין", "לא", "מסקי", "הבלא"] ∧
     (words.drop 8).take 1 = ["לענין"]) ∧
    (restricted true true d ≠ restricted true false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.InsulatingWithResidueAndRestingAboveIt
