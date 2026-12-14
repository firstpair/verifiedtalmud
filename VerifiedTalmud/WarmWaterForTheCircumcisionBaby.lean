import VerifiedTalmud.Catalog
/-! 67b:16–17. Abaye objects that no eruv was made. The flags mark a courtyard eruv and a merging of alleys. Rabbah: tell a gentile to bring it, since the circumcision is pressing. The flags mark a permitted carrying and urgency. -/
namespace Talmud.WarmWaterForTheCircumcisionBaby
open Catalog

def paragraph16 : List String := ["ההוא", "ינוקא", "דאשתפיך", "חמימיה", "אמר", "להו", "רבה", "נייתו", "ליה", "חמימי", "מגו", "ביתאי", "א\"ל", "אביי", "והא", "לא", "ערבינן"]
def paragraph17 : List String := ["א\"ל", "נסמוך", "אשיתוף", "א\"ל", "הא", "לא", "שתפינן", "נימרו", "ליה", "לנכרי", "ליתי", "ליה"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayCarry (eruvCourtyards mergedAlleys : Bool) := eruvCourtyards || mergedAlleys
abbrev askGentile (canCarry urgent : Bool) := !canCarry && urgent

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 5 = ["נייתו", "ליה", "חמימי", "מגו", "ביתאי"]) ∧
    (mayCarry false false = false ∧ mayCarry e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 5 = ["נימרו", "ליה", "לנכרי", "ליתי", "ליה"]) ∧
    (askGentile (mayCarry false false) true = true ∧ askGentile true u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.WarmWaterForTheCircumcisionBaby
