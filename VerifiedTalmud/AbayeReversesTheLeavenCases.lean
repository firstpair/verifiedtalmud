import VerifiedTalmud.Catalog
/-! 5b:9–10. Track only the paired extremes of subjection and shared residence. Leave the mixed cases open. The more closely connected case comes first. The extension is to the person lacking both connections. -/
namespace Talmud.AbayeReversesTheLeavenCases
open Catalog

def paragraph9 : List String := ["אמר", "מר", "אין", "לי", "אלא", "בנכרי", "שלא", "כיבשתו", "ואין", "שרוי", "עמך", "בחצר", "נכרי", "שכיבשתו", "ושרוי", "עמך", "בחצר", "מנין", "ת\"ל", "לא", "ימצא"]
def paragraph10 : List String := ["כלפי", "לייא", "אמר", "אביי", "איפוך"]

def words : List String := paragraph9 ++ paragraph10
abbrev connected (subject resident : Bool) := subject && resident
abbrev reverseCases (a b : Bool) := (b,a)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 24).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 7 = ["בנכרי", "שלא", "כיבשתו", "ואין", "שרוי", "עמך", "בחצר"] ∧
     (words.drop 12).take 6 = ["נכרי", "שכיבשתו", "ושרוי", "עמך", "בחצר", "מנין"]) ∧
    ((connected false false, connected true true) = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 5 = ["כלפי", "לייא", "אמר", "אביי", "איפוך"]) ∧
    (reverseCases (connected false false) (connected true true) = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeReversesTheLeavenCases
