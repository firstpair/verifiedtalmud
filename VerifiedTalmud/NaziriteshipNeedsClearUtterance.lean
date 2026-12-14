import VerifiedTalmud.Catalog
/-! 82a:6–8. The flags mark that the man lost the wager and that this is clear. Rabbi Yehuda in Rabbi Tarfon’s name: naziriteship needs a clear pronouncement, so a doubt binds no one. The flags mark that the player knows the outcome and that he is willing to transfer. Without knowing whether he will win, he does not resolve to transfer, as in the nazirite case. -/
namespace Talmud.NaziriteshipNeedsClearUtterance
open Catalog

def paragraph6 : List String := ["ההיא", "דרבי", "יהודה", "א\"ר", "טרפון", "היא"]
def paragraph7 : List String := ["דתניא", "א\"ר", "יהודה", "משום", "ר\"ט", "לעולם", "אין", "אחד", "מהן", "נזיר", "לפי", "שאין", "נזירות", "אלא", "להפלאה"]
def paragraph8 : List String := ["אלמא", "כיון", "דמספקא", "ליה", "אי", "נזיר", "אי", "לא", "נזיר", "הוא", "לא", "משעביד", "נפשיה", "הכא", "נמי", "כיון", "דלא", "ידע", "אי", "קני", "אי", "לא", "קני", "לא", "גמר", "ומקנה:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev nazirite (lostWager certain : Bool) : Bool := lostWager && certain
abbrev transfers (knowsOutcome willing : Bool) : Bool := knowsOutcome && willing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["ההיא", "דרבי", "יהודה"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 4).take 2 = ["טרפון", "היא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 16).take 5 = ["לפי", "שאין", "נזירות", "אלא", "להפלאה"]) ∧
    (nazirite l false = false ∧ nazirite true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 36).take 10 = ["כיון", "דלא", "ידע", "אי", "קני", "אי", "לא", "קני", "לא", "גמר"]) ∧
    (transfers false w = false ∧ transfers true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NaziriteshipNeedsClearUtterance
