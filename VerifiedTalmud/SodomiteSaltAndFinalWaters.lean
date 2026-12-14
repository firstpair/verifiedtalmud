import VerifiedTalmud.Catalog
/-! 17b:6–7. The flags mark Sodomite salt on the hands and its power to blind. The first flag marks a meal and the second measuring salt apart from a meal. The translation reads the answer as “there is no need to ask”: he certainly must wash. -/
namespace Talmud.SodomiteSaltAndFinalWaters
open Catalog

def paragraph6 : List String := ["אמר", "רב", "חייא", "בר", "אשי", "מפני", "מה", "אמרו", "מים", "אחרונים", "חובה", "מפני", "שמלח", "סדומית", "יש", "שמסמא", "את", "העינים"]
def paragraph7 : List String := ["אמר", "אביי", "ומשתכחא", "כקורטא", "בכורא", "א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "כייל", "מילחא", "מאי", "א\"ל", "[הא]", "לא", "מיבעיא:"]

def words : List String := paragraph6 ++ paragraph7
abbrev danger (saltOnHands blinds : Bool) := saltOnHands && blinds
abbrev mustWash (ateMeal measuredSalt : Bool) := ateMeal || measuredSalt

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 0).take 5 = ["אמר", "רב", "חייא", "בר", "אשי"]) else
  if p = «abaye» then decide ((words.drop 18).take 3 = ["אמר", "אביי", "ומשתכחא"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 24).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 28).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 7 = ["מפני", "שמלח", "סדומית", "יש", "שמסמא", "את", "העינים"]) ∧
    (danger p b = true ↔ (p = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (a m : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 30).take 3 = ["כייל", "מילחא", "מאי"]) ∧
    (mustWash a m = false ↔ (a = false ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.SodomiteSaltAndFinalWaters
