import VerifiedTalmud.Catalog
/-! 20a:6–7. Only if the meat became susceptible through the esteem of sacred things. The second flag is an explanation through liquid, which leaves the question open. The cow of a peace offering was led through a river and slaughtered while the water was still moist on it. -/
namespace Talmud.CowLedThroughTheRiver
open Catalog

def paragraph6 : List String := ["תיפשוט", "דבעי", "ריש", "לקיש", "צריד", "של", "מנחות", "מונין", "בו", "ראשון", "ושני", "או", "לא"]
def paragraph7 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כגון", "שהיתה", "פרה", "של", "זבחי", "שלמים", "והעבירה", "בנהר", "ושחטה", "ועדיין", "משקה", "טופח", "עליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev dilemmaSettled (byEsteem byLiquid : Bool) := byEsteem && !byLiquid
abbrev susceptible (wetAtSlaughter stillMoist : Bool) := wetAtSlaughter && stillMoist

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["דבעי", "ריש", "לקיש"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 3 = ["אמר", "שמואל", "כגון"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 9 = ["צריד", "של", "מנחות", "מונין", "בו", "ראשון", "ושני", "או", "לא"]) ∧
    (dilemmaSettled true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 7 = ["והעבירה", "בנהר", "ושחטה", "ועדיין", "משקה", "טופח", "עליה"]) ∧
    (susceptible true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CowLedThroughTheRiver
