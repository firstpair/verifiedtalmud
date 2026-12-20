import VerifiedTalmud.Catalog
/-! 71a:20. Read the clause after Rav Naḥman bar Yitzḥak’s analysis of the pronoun. The next side lists the guarantor among participants in a prohibited transaction between Jews. An unrestricted reading therefore fails. The historical argument concerns a non-Jewish creditor and separates the order of collection from the charge itself. Record the two assumptions of the proposed reading in that setting alone. -/
namespace Talmud.TheLimitsOfTheGuarantorClause
open Catalog

def words : List String := ["תנו", "רבנן", "אל", "תקח", "מאתו", "נשך", "ותרבית", "אבל", "אתה", "נעשה", "לו", "ערב"]
def context71ap19 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מי", "כתיב", "אל", "תקח", "מאתם", "מאתו", "כתיב", "מישראל"]
def context71bp3 : List String := ["אמר", "רב", "ששת", "שקיבל", "עליו", "לדון", "בדיני", "ישראל", "אי", "קיבל", "עליו", "לדון", "בדיני", "ישראל", "רבית", "נמי", "לא", "לשקול", "אמר", "רב", "ששת", "שקיבל", "עליו", "לזו", "ולא", "קיבל", "עליו", "לזו:"]
def context71bp1 : List String := ["ערב", "למאן", "אילימא", "ערב", "לישראל", "והא", "תנא", "אלו", "עוברין", "בלא", "תעשה", "המלוה", "והלוה", "הערב", "והעדים"]
def context71bp2 : List String := ["אלא", "לנכרי", "וכיון", "דדיניה", "דנכרי", "דאזיל", "בתר", "ערבא", "איהו", "ניהו", "דקא", "שקיל", "מיניה", "רביתא"]


def proposedCase (external primaryBorrowerFirst retainsCharge : Bool) :=
  external && primaryBorrowerFirst && retainsCharge

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((context71ap19.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-sheshet» then decide ((context71bp3.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem scope (first charge : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (context71bp1.drop 11).take 4 = ["המלוה", "והלוה", "הערב", "והעדים"] ∧
     (words.drop 2).take 10 = ["אל", "תקח", "מאתו", "נשך", "ותרבית", "אבל", "אתה", "נעשה", "לו", "ערב"]) ∧
    (proposedCase false first charge = false ∧ proposedCase true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases charge <;> decide

theorem conditions (first charge : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (context71bp1.drop 11).take 4 = ["המלוה", "והלוה", "הערב", "והעדים"] ∧
     (context71bp2.drop 5).take 3 = ["דאזיל", "בתר", "ערבא"] ∧
     (words.drop 7).take 5 = ["אבל", "אתה", "נעשה", "לו", "ערב"]) ∧
    (proposedCase true first charge = true ↔ first = true ∧ charge = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases charge <;> decide

end Talmud.TheLimitsOfTheGuarantorClause
