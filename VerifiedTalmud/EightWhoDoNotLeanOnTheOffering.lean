import VerifiedTalmud.Catalog
/-! 93a:11. Categories 0 to 7 are the excluded: deaf-mute, imbecile, minor, blind person, gentile, slave, agent, woman; 8 stands for everyone else. Eight in all. -/
namespace Talmud.EightWhoDoNotLeanOnTheOffering
open Catalog

def words : List String := ["מתני׳", "הכל", "סומכין", "חוץ", "מחרש", "שוטה", "וקטן", "וסומא", "ועובד", "כוכבים", "והעבד", "והשליח", "והאשה"]

abbrev excluded : Nat := 8
abbrev leans (category : Nat) : Bool := category ≥ excluded

theorem textualCase  :
    ((words.drop 1).take 6 = ["הכל", "סומכין", "חוץ", "מחרש", "שוטה", "וקטן"]) ∧
    (leans 0 = false ∧ leans 2 = false ∧ leans 8 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["וסומא", "ועובד", "כוכבים", "והעבד", "והשליח", "והאשה"]) ∧
    (excluded = 8 ∧ leans 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightWhoDoNotLeanOnTheOffering
