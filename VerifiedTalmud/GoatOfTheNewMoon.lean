import VerifiedTalmud.Catalog
/-! 60b:4. The first flag marks the goat of the New Moon, the second the diminishing of the moon. God says to bring atonement for His diminishing the moon. The first flag marks the goat of the New Moon, the second the goat of another festival. Only of the New Moon goat is it said “to the Lord”, which he reads as an atonement for the Holy One’s diminishing the moon. -/
namespace Talmud.GoatOfTheNewMoon
open Catalog

def words : List String := ["חזייה", "דלא", "קא", "מיתבא", "דעתה", "אמר", "הקב\"ה", "הביאו", "כפרה", "עלי", "שמיעטתי", "את", "הירח", "והיינו", "דאמר", "ר\"ש", "בן", "לקיש", "מה", "נשתנה", "שעיר", "של", "ראש", "חדש", "שנאמר", "בו", "(במדבר", "כח,", "טו)", "לה'", "אמר", "הקב\"ה", "שעיר", "זה", "יהא", "כפרה", "על", "שמיעטתי", "את", "הירח"]

abbrev atonementFor (newMoonGoat diminishedMoon : Bool) : Bool := newMoonGoat && diminishedMoon
abbrev saysToTheLord (newMoon otherFestival : Bool) : Bool := newMoon && !otherFestival

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 3 = ["ר\"ש", "בן", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 6 = ["הביאו", "כפרה", "עלי", "שמיעטתי", "את", "הירח"]) ∧
    (atonementFor true true = true ∧ atonementFor false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 8 = ["מה", "נשתנה", "שעיר", "של", "ראש", "חדש", "שנאמר", "בו"]) ∧
    (saysToTheLord true false = true ∧ saysToTheLord n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.GoatOfTheNewMoon
