import VerifiedTalmud.Catalog
/-! 80b:18–20. The first flag selects Rav Adda bar Ahava’s view; the second says the parties are still sitting and engaged in the matter; the third that the woman has remarried. For Shmuel only the second flag counts. On Rav Adda’s view the time counts as “after some time” exactly when she has remarried, so the mishna’s second husband is present in that case, whatever the parties are doing. -/
namespace Talmud.ImmediatelyOrAfterSomeTime
open Catalog

def paragraph18 : List String := ["היכי", "דמי", "לאלתר", "והיכי", "דמי", "לאחר", "זמן", "אמר", "רב", "יהודה", "אמר", "שמואל", "כל", "זמן", "שיושבין", "ועסוקין", "באותו", "ענין", "זהו", "לאלתר", "עמדו", "זהו", "לאחר", "זמן"]
def paragraph19 : List String := ["ורב", "אדא", "בר", "אהבה", "אמר", "לא", "נישאת", "זהו", "לאלתר", "נישאת", "זהו", "לאחר", "זמן"]
def paragraph20 : List String := ["תנן", "לא", "כל", "הימנו", "מן", "הראשון", "לאבד", "זכותו", "של", "שני", "בשלמא", "לרב", "אדא", "בר", "אהבה", "היינו", "דקתני", "שני", "אלא", "לשמואל", "מאי", "שני"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev immediate (addaView stillSitting remarried : Bool) : Bool := if addaView then !remarried else stillSitting

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 3 = ["אמר", "שמואל", "כל"]) else
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 24).take 5 = ["ורב", "אדא", "בר", "אהבה", "אמר"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 12).take 8 = ["כל", "זמן", "שיושבין", "ועסוקין", "באותו", "ענין", "זהו", "לאלתר"]) ∧
    (immediate false s m = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 47).take 8 = ["בשלמא", "לרב", "אדא", "בר", "אהבה", "היינו", "דקתני", "שני"]) ∧
    (immediate true s true = false ∧ immediate true s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ImmediatelyOrAfterSomeTime
