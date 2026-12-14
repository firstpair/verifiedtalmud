import VerifiedTalmud.Catalog
/-! 72b:6–7. The third flag chooses the baraita over Shmuel’s definition. Shmuel looks to her speaking aloud about intimacy, the baraita to her being heard in another courtyard. The baraita’s case would be a blemish and belongs in the list of blemishes, where it is not taught, so the first answer stands. -/
namespace Talmud.LoudWomanDefined
open Catalog

def paragraph6 : List String := ["רבי", "טרפון", "אומר", "אף", "הקולנית:", "מאי", "קולנית", "אמר", "רב", "יהודה", "אמר", "שמואל", "במשמעת", "קולה", "על", "עסקי", "תשמיש", "במתניתא", "תנא", "במשמשת", "בחצר", "זו", "ונשמע", "קולה", "בחצר", "אחרת"]
def paragraph7 : List String := ["וניתנייה", "גבי", "מומין", "במתניתין", "אלא", "מחוורתא", "כדשנין", "מעיקרא:"]

def words : List String := paragraph6 ++ paragraph7
abbrev loud (aboutIntimacy heardNextDoor baraita : Bool) := if baraita then heardNextDoor else aboutIntimacy
abbrev stands (baraita listedAmongBlemishes : Bool) := !baraita || listedAmongBlemishes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 1).take 2 = ["טרפון", "אומר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (a h : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 7 = ["במשמשת", "בחצר", "זו", "ונשמע", "קולה", "בחצר", "אחרת"]) ∧
    (loud a h false = a ∧ loud a h true = h) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 3 = ["אלא", "מחוורתא", "כדשנין"]) ∧
    (stands true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LoudWomanDefined
