import VerifiedTalmud.Catalog
/-! 31a:8–9. The first flag marks his own firstling, the second a single expert. He may examine all firstlings except his own. As Rav Ḥisda said in the name of Rabbi Yoḥanan, a single expert; one who is not an expert may not examine alone. -/
namespace Talmud.SingleExpertAndHisOwnFirstling
open Catalog

def paragraph8 : List String := ["אמר", "מר", "כל", "הבכורות", "אדם", "רואה", "חוץ", "משל", "עצמו", "במאי", "עסקינן", "אילימא", "בחד", "מי", "מהימן", "אלא", "בתלתא", "ומי", "חשידי", "והתנן", "מיאנה", "או", "שחלצה", "בפניו", "ישאנה", "מפני", "שהוא", "בית", "דין"]
def paragraph9 : List String := ["לעולם", "בחד", "וכדאמר", "רב", "חסדא", "א\"ר", "יוחנן", "ביחיד", "מומחה", "הכא", "נמי", "ביחיד", "מומחה"]

def words : List String := paragraph8 ++ paragraph9
abbrev examines (ownAnimal singleExpert : Bool) : Bool := !ownAnimal && singleExpert

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 32).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["כל", "הבכורות", "אדם", "רואה", "חוץ", "משל", "עצמו"]) ∧
    (examines true true = false ∧ examines false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 2 = ["ביחיד", "מומחה"]) ∧
    (examines o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SingleExpertAndHisOwnFirstling
