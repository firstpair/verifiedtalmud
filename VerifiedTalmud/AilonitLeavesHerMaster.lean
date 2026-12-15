import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4a:18–20. The first flag says the maidservant is an ailonit, who never shows the signs of youth, the second that the verse applies. Without the verse an ailonit would not leave at adulthood. The first flag says signs of youth appeared, the second that she reached adulthood. Signs, which do not free her from her father, free her from her master; adulthood, which frees her from her father, does so all the more. -/
namespace Talmud.AilonitLeavesHerMaster
open Catalog

def paragraph18 : List String := ["אלא", "אמר", "אביי", "לא", "נצרכה", "אלא", "לבגר", "דאילונית"]
def paragraph19 : List String := ["סד\"א", "בנערות", "תיפוק", "בבגרות", "לא", "תיפוק", "קמ\"ל"]
def paragraph20 : List String := ["מתקיף", "לה", "מר", "בר", "רב", "אשי", "ולאו", "ק\"ו", "הוא", "ומה", "סימנין", "שאין", "מוציאין", "מרשות", "אב", "מוציאין", "מרשות", "אדון", "בגרות", "שמוציאה", "מרשות", "אב", "אינו", "דין", "שמוציאה", "מרשות", "אדון"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev freedAtAdulthood (ailonit verse : Bool) : Bool := !ailonit || verse
abbrev leavesMaster (signs adulthood : Bool) : Bool := signs || adulthood

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "אביי"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 15).take 6 = ["מתקיף", "לה", "מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 3).take 5 = ["לא", "נצרכה", "אלא", "לבגר", "דאילונית"]) ∧
    (freedAtAdulthood true true = true ∧ freedAtAdulthood true false = false ∧ freedAtAdulthood false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 33).take 9 = ["בגרות", "שמוציאה", "מרשות", "אב", "אינו", "דין", "שמוציאה", "מרשות", "אדון"]) ∧
    (leavesMaster false true = true ∧ leavesMaster true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AilonitLeavesHerMaster
