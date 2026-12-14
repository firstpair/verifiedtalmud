import VerifiedTalmud.Catalog
/-! 13b:12–13. An ox that gored and was then consecrated or declared ownerless. Flags: it gored; consecrated before the verdict. Even then it is exempt: “and its owner was warned … and it killed” requires the same ownership at the death, the court hearing and the verdict. -/
namespace Talmud.ConsecratedAfterGoring
open Catalog

def paragraph12 : List String := ["רבינא", "אמר", "למעוטי", "נגח", "ואח\"כ", "הקדיש", "נגח", "ואח\"כ", "הפקיר"]
def paragraph13 : List String := ["תניא", "נמי", "הכי", "יתר", "על", "כן", "אמר", "ר'", "יהודה", "אפי'", "נגח", "ואח\"כ", "הקדיש", "נגח", "ואח\"כ", "הפקיר", "פטור", "שנאמר", "(שמות", "כא,", "כט)", "והועד", "בבעליו", "והמית", "איש", "וגו'", "עד", "שתהא", "מיתה", "והעמדה", "בדין", "שוין", "כאחד"]

def words : List String := paragraph12 ++ paragraph13
abbrev liable (gored consecratedBeforeVerdict : Bool) := gored && !consecratedBeforeVerdict
abbrev ownerStable (atGoring atVerdict : Bool) := atGoring && atVerdict

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 3 = ["אמר", "ר'", "יהודה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["רבינא", "אמר", "למעוטי", "נגח"]) ∧
    (liable g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (v : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 6 = ["יתר", "על", "כן", "אמר", "ר'", "יהודה"]) ∧
    (ownerStable true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ConsecratedAfterGoring
