import VerifiedTalmud.Catalog
/-! 8b:4–5. The first flag marks that view, which forbids any sap of orla. Its author is given only by an abbreviation and is not named here. Sap of the leaves and of the roots is permitted. Sap of the unripe figs is forbidden because it is fruit. -/
namespace Talmud.SapOfUnripeFigs
open Catalog

def paragraph4 : List String := ["א\"ל", "ר'", "ירמיה", "לר'", "זירא", "ואת", "לא", "תסברא", "דמאן", "תנא", "קטפא", "פירא", "ר\"א", "הוא", "והתנן", "ר\"א", "אומר", "המעמיד", "בשרף", "ערלה", "אסור"]
def paragraph5 : List String := ["אפילו", "תימא", "רבנן", "ע\"כ", "לא", "פליגי", "רבנן", "עליה", "דר\"א", "אלא", "בקטפא", "דגווזא", "אבל", "בקטפא", "דפירא", "מודו", "ליה", "דתנן", "א\"ר", "יהושע", "שמעתי", "בפירוש", "שהמעמיד", "בשרף", "העלין", "בשרף", "העיקרין", "מותר", "בשרף", "הפגין", "אסור", "מפני", "שהוא", "פרי"]

def words : List String := paragraph4 ++ paragraph5
abbrev forbidden (strictView sapOfFruit : Bool) := strictView || sapOfFruit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 1 = ["זירא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 40).take 3 = ["יהושע", "שמעתי", "בפירוש"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 17).take 4 = ["המעמיד", "בשרף", "ערלה", "אסור"]) ∧
    (forbidden true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 49).take 6 = ["בשרף", "הפגין", "אסור", "מפני", "שהוא", "פרי"]) ∧
    (forbidden false f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SapOfUnripeFigs
