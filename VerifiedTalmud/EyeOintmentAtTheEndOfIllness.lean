import VerifiedTalmud.Catalog
/-! 22a:13–14. The flags say there is danger and that the illness is at its end. Where there is danger it is permitted even on Shabbat; Rav Ashi asks Ameimar about the end of the illness, and Ameimar forbids it. The first flag says the wood is extinguished to save it, the second that it is extinguished so the house will not fill with smoke. Saving the wood does not permit extinguishing; preventing smoke does. -/
namespace Talmud.EyeOintmentAtTheEndOfIllness
open Catalog

def paragraph13 : List String := ["בעא", "מיניה", "רב", "אשי", "מאמימר", "מהו", "לכחול", "את", "העין", "ביו\"ט", "היכא", "דאיכא", "סכנה", "כגון", "רירא", "דיצא", "דמא", "דמעתא", "וקדחתא", "ותחלת", "אוכלא", "לא", "מבעיא", "לי", "דאפי'", "בשבת", "שרי", "כי", "קמבעיא", "לי", "סוף", "אוכלא", "ופצוחי", "עינא", "מאי", "א\"ל", "אסור"]
def paragraph14 : List String := ["איתיביה", "אין", "מכבין", "את", "הבקעת", "ושני", "ליה", "כדשנין"]

def words : List String := paragraph13 ++ paragraph14
abbrev permittedOnFestival (danger endOfIllness : Bool) : Bool := danger && !endOfIllness
abbrev ruledBy (asker : Person) : Person := if asker = «rav-ashi» then «amemar» else asker
abbrev mayExtinguish (toSaveWood againstSmoke : Bool) : Bool := againstSmoke

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «amemar» then decide ((words.drop 4).take 1 = ["מאמימר"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 30).take 5 = ["סוף", "אוכלא", "ופצוחי", "עינא", "מאי"]) ∧
    (ruledBy «rav-ashi» = «amemar» ∧ permittedOnFestival true false = true ∧ permittedOnFestival true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 38).take 4 = ["אין", "מכבין", "את", "הבקעת"]) ∧
    (mayExtinguish w s = s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.EyeOintmentAtTheEndOfIllness
