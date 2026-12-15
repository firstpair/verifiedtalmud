import VerifiedTalmud.Catalog
/-! 83a:2–5. Model the cited Yom Kippur cases with one patient and one expert. True records an assertion of need. Restrict the reconstruction to the patient denying need and either no dissenting expert or one dissenting expert in the cases described. -/
namespace Talmud.OpposedReportsOfNeedOnTheFast
open Catalog

def paragraph2 : List String := ["חולה", "מאכילין", "אותו", "על", "פי", "בקיאין", "אמר", "ר'", "ינאי", "חולה", "אומר", "צריך", "ורופא", "אומר", "אינו", "צריך", "שומעין", "לחולה", "מ\"ט", "(משלי", "יד,", "י)", "לב", "יודע", "מרת", "נפשו", "פשיטא", "מהו", "דתימא", "רופא", "קים", "ליה", "טפי", "קמ\"ל"]
def paragraph3 : List String := ["רופא", "אומר", "צריך", "וחולה", "אומר", "אינו", "צריך", "שומעין", "לרופא", "מ\"ט", "תונבא", "הוא", "דנקיט", "ליה"]
def paragraph4 : List String := ["תנן", "חולה", "מאכילין", "אותו", "ע\"פ", "בקיאין", "ע\"פ", "בקיאין", "אין", "ע\"פ", "עצמו", "לא", "ע\"פ", "בקיאין", "אין", "על", "פי", "בקי", "אחד", "לא"]
def paragraph5 : List String := ["הכא", "במאי", "עסקינן", "דאמר", "לא", "צריכנא", "וליספו", "ליה", "ע\"פ", "בקי", "לא", "צריכא", "דאיכא", "אחרינא", "בהדיה", "דאמר", "לא", "צריך", "מאכילין", "אותו", "ע\"פ", "בקיאין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev oneExpert (patient expert : Bool) := patient || expert
abbrev requiredWhenPatientDenies (dissent : Bool) : Nat := if dissent then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 6).take 3 = ["אמר", "ר'", "ינאי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 9).take 9 = ["חולה", "אומר", "צריך", "ורופא", "אומר", "אינו", "צריך", "שומעין", "לחולה"] ∧
     (words.drop 34).take 9 = ["רופא", "אומר", "צריך", "וחולה", "אומר", "אינו", "צריך", "שומעין", "לרופא"]) ∧
    (oneExpert p (!p) = true ∧ oneExpert (!p) p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 60).take 8 = ["ע\"פ", "בקיאין", "אין", "על", "פי", "בקי", "אחד", "לא"] ∧
     (words.drop 71).take 3 = ["דאמר", "לא", "צריכנא"] ∧
     (words.drop 80).take 6 = ["דאיכא", "אחרינא", "בהדיה", "דאמר", "לא", "צריך"]) ∧
    (requiredWhenPatientDenies false = 1 ∧ requiredWhenPatientDenies true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpposedReportsOfNeedOnTheFast
