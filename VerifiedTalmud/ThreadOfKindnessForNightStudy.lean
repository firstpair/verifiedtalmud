import VerifiedTalmud.Catalog
/-! 3b:15. First flag: he occupies himself with Torah; second: he does so in this world. Such a person has a thread of kindness drawn over him in the World to Come. 0 stands for night, 1 for day: this world is likened to night, the World to Come to day. -/
namespace Talmud.ThreadOfKindnessForNightStudy
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "ר\"ל", "כל", "העוסק", "בתורה", "בעולם", "הזה", "הדומה", "ללילה", "הקב\"ה", "מושך", "עליו", "חוט", "של", "חסד", "בעולם", "הבא", "הדומה", "ליום", "שנאמר", "יומם", "יצוה", "ה'", "חסדו", "וגו'"]

abbrev kindness (studiesTorah inThisWorld : Bool) : Bool := studiesTorah && inThisWorld
abbrev likenedTo (thisWorld : Bool) : Nat := if thisWorld then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 5 = ["כל", "העוסק", "בתורה", "בעולם", "הזה"]) ∧
    (kindness true true = true ∧ kindness s false = false ∧ kindness false w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 2 = ["הדומה", "ללילה"]) ∧
    (likenedTo true = 0 ∧ likenedTo false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreadOfKindnessForNightStudy
