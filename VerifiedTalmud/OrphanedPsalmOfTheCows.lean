import VerifiedTalmud.Catalog
/-! 24b:16. The first flag marks a psalm naming its author, the second one naming its occasion. Reish Lakish says it was an orphaned psalm, Psalms 98, which names neither. The flag marks Rabbi Elazar’s view; the number is the psalm. Reish Lakish names Psalms 98, Rabbi Elazar Psalms 99, “The Lord reigns; let the peoples tremble”. Plain Rabbi Elazar is the Amora rabbi-elazar-b-pedat. -/
namespace Talmud.OrphanedPsalmOfTheCows
open Catalog

def words : List String := ["ור\"ש", "בן", "לקיש", "אמר", "מזמורא", "יתמא", "(תהלים", "צח,", "א)", "מזמור", "שירו", "לה'", "שיר", "חדש", "כי", "נפלאות", "עשה", "הושיעה", "לו", "ימינו", "וזרוע", "קדשו", "ר'", "אלעזר", "אמר", "(תהלים", "צט,", "א)", "ה'", "מלך", "ירגזו", "עמים"]

abbrev orphaned (namesAuthor namesEvent : Bool) : Bool := !namesAuthor && !namesEvent
abbrev psalmOfCows (elazarView : Bool) : Nat := if elazarView then 99 else 98

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["בן", "לקיש"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 23).take 1 = ["אלעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 2 = ["מזמורא", "יתמא"]) ∧
    (orphaned false false = true ∧ orphaned true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 29).take 3 = ["מלך", "ירגזו", "עמים"]) ∧
    (psalmOfCows true = 99 ∧ psalmOfCows false = 98) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrphanedPsalmOfTheCows
