import VerifiedTalmud.Catalog
/-! 104b:2–4. The flags mark a cistern about which arguments were advanced and its being permitted afterwards. For Shmuel the name means both happened. The baraita’s “only this one” refutes him. The flags mark a well of living water and water kept fresh, as in “as a well keeps its water fresh”. The name describes a spring well. -/
namespace Talmud.HekerWellOfLivingWater
open Catalog

def paragraph2 : List String := ["ומבאר", "הקר:", "מאי", "באר", "הקר", "אמר", "שמואל", "בור", "שהקרו", "עליה", "דברים", "והתירוה"]
def paragraph3 : List String := ["מיתיבי", "לא", "כל", "הבורות", "הקרות", "התירו", "אלא", "זו", "בלבד", "ואי", "אמרת", "שהקרו", "דברים", "עליה", "מאי", "זו", "בלבד"]
def paragraph4 : List String := ["אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "באר", "מים", "חיים", "שנאמר", "(ירמיהו", "ו,", "ז)", "כהקיר", "ביר", "מימיה", "וגו'"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev shmuelReading (debated permittedAfter : Bool) := debated && permittedAfter
abbrev hekerWell (livingWater keepsFresh : Bool) := livingWater && keepsFresh

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 31).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (d p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 7).take 5 = ["בור", "שהקרו", "עליה", "דברים", "והתירוה"]) ∧
    (shmuelReading true true = true ∧ shmuelReading false p = false ∧ shmuelReading d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (l k : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 35).take 3 = ["באר", "מים", "חיים"]) ∧
    (hekerWell true true = true ∧ hekerWell false k = false ∧ hekerWell l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases k <;> decide

end Talmud.HekerWellOfLivingWater
