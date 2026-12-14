import VerifiedTalmud.Catalog
/-! 53a:11–13. The flag marks that the bearer is found to be an Israelite. Near sunset an adult with a torch is certainly a gentile. Only a child leaves a doubt to check. -/
namespace Talmud.ChildWithTorchOutsideTown
open Catalog

def paragraph11 : List String := ["ת\"ר", "היה", "מהלך", "חוץ", "לכרך", "וראה", "תינוק", "ואבוקה", "בידו", "בודק", "אחריו", "אם", "ישראל", "הוא", "מברך", "אם", "נכרי", "הוא", "אינו", "מברך"]
def paragraph12 : List String := ["מאי", "איריא", "תינוק", "אפי'", "גדול", "נמי"]
def paragraph13 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "הכא", "בסמוך", "לשקיעת", "החמה", "עסקי'", "גדול", "מוכחא", "מילתא", "דודאי", "נכרי", "הוא", "תינוק", "אימר", "ישראל", "הוא", "אקרי", "ונקיט:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev blesses (israelite : Bool) := israelite
abbrev doubtful (child : Bool) := child

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 28).take 4 = ["יהודה", "אמר", "רב", "הכא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 9 = ["אם", "ישראל", "הוא", "מברך", "אם", "נכרי", "הוא", "אינו", "מברך"]) ∧
    (blesses i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 6 = ["גדול", "מוכחא", "מילתא", "דודאי", "נכרי", "הוא"]) ∧
    (doubtful c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ChildWithTorchOutsideTown
