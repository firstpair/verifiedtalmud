import VerifiedTalmud.Catalog
/-! 70a:21–22. The rest of the chain is reported in two versions, so only Rav Ḥisda is linked. Code the grapevine as 1. The baraita gives this as Rabbi Meir’s view; his name is abbreviated there and is not linked. The vine is why Adam’s sin is Noah’s lesson. -/
namespace Talmud.VineWasTheForbiddenTree
open Catalog

def paragraph21 : List String := ["ויחל", "נח", "איש", "האדמה", "ויטע", "כרם", "אמר", "רב", "חסדא", "אמר", "רב", "עוקבא", "ואמרי", "לה", "מר", "עוקבא", "א\"ר", "זכאי", "א\"ל", "הקב\"ה", "לנח", "נח", "לא", "היה", "לך", "ללמד", "מאדם", "הראשון", "שלא", "גרם", "לו", "אלא", "יין", "כמאן", "דאמר", "אותו", "אילן", "שאכל", "ממנו", "אדם", "הראשון", "גפן", "היה"]
def paragraph22 : List String := ["דתניא", "ר\"מ", "אומר", "אותו", "אילן", "שאכל", "אדם", "הראשון", "ממנו", "גפן", "היה"]

def words : List String := paragraph21 ++ paragraph22
abbrev shouldHaveLearned (teacher learner : Person) : Bool := decide (teacher = «adam» ∧ learner = «noah»)
abbrev treeOf (eater : Person) : Nat := if eater = «adam» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 8).take 1 = ["חסדא"]) else
  if p = «noah» then decide ((words.drop 1).take 1 = ["נח"]) else
  if p = «adam» then decide ((words.drop 39).take 2 = ["אדם", "הראשון"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «noah» = true ∧
     inPassage «adam» = true ∧
     (words.drop 21).take 12 = ["נח", "לא", "היה", "לך", "ללמד", "מאדם", "הראשון", "שלא", "גרם", "לו", "אלא", "יין"]) ∧
    (shouldHaveLearned «adam» «noah» = true ∧ shouldHaveLearned «noah» «adam» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «noah» = true ∧
     inPassage «adam» = true ∧
     (words.drop 46).take 8 = ["אותו", "אילן", "שאכל", "אדם", "הראשון", "ממנו", "גפן", "היה"]) ∧
    (treeOf «adam» = 1 ∧ shouldHaveLearned «adam» «noah» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VineWasTheForbiddenTree
