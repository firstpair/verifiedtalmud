import VerifiedTalmud.Catalog
/-! 18b:7–8. The flags mark one who is counted among the besiegers and one who goes for the city’s welfare. He may go only if not counted with them. The first flag marks Rabbi Natan’s view, the second that one can cry out to save a life or testify to free a widow. The first Tanna forbids it as a seat of scoffers. -/
namespace Talmud.StadiumsAndBesiegersCamps
open Catalog

def paragraph7 : List String := ["בשלמא", "כרקום", "אכרקום", "ל\"ק", "כאן", "במתחשב", "עמהן", "כאן", "בשאין", "מתחשב", "עמהן", "אלא", "איצטדינין", "אאיצטדינין", "קשיא"]
def paragraph8 : List String := ["תנאי", "היא", "דתניא", "אין", "הולכין", "לאיצטדינין", "מפני", "מושב", "לצים", "ור'", "נתן", "מתיר", "מפני", "שני", "דברים", "אחד", "מפני", "שצווח", "ומציל", "ואחד", "מפני", "שמעיד", "עדות", "אשה", "להשיאה"]

def words : List String := paragraph7 ++ paragraph8
abbrev campPermitted (countedWithThem forTheCity : Bool) := forTheCity && !countedWithThem
abbrev stadiumPermitted (natanView saveOrTestify : Bool) := natanView && saveOrTestify

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 24).take 3 = ["ור'", "נתן", "מתיר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 4).take 7 = ["כאן", "במתחשב", "עמהן", "כאן", "בשאין", "מתחשב", "עמהן"]) ∧
    (campPermitted true true = false ∧ campPermitted false true = true ∧ campPermitted c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 24).take 6 = ["ור'", "נתן", "מתיר", "מפני", "שני", "דברים"]) ∧
    (stadiumPermitted false s = false ∧ stadiumPermitted true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StadiumsAndBesiegersCamps
