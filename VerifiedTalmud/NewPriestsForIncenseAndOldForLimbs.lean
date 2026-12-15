import VerifiedTalmud.Catalog
/-! 32b:10. The flag marks a priest who has never offered incense; task 0 is the incense, task 1 bringing up the limbs. Only newcomers take part in the incense lottery. The flag is as before. For bringing the limbs from the ramp to the altar, new and old priests draw lots together. Rabbi Eliezer ben Yaakov, who comments in the same paragraph, is left unnamed because his two catalog entries cannot be told apart. -/
namespace Talmud.NewPriestsForIncenseAndOldForLimbs
open Catalog

def words : List String := ["ב", "אמר", "להם", "חדשים", "לקטרת", "בואו", "והפיסו", "זכה", "מי", "שזכה", "אמר", "להם", "חדשים", "עם", "ישנים", "בואו", "והפיסו", "מי", "מעלה", "אברים", "מן", "הכבש", "למזבח", "ר\"א", "בן", "יעקב", "אומר", "המעלה", "אברים", "לכבש", "הוא", "מעלה", "אותן", "ע\"ג", "המזבח:"]

abbrev eligible (newcomer : Bool) (task : Nat) : Bool := if task = 0 then newcomer else true

theorem textualCase (n : Bool) :
    ((words.drop 3).take 4 = ["חדשים", "לקטרת", "בואו", "והפיסו"]) ∧
    (eligible n 0 = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    ((words.drop 12).take 5 = ["חדשים", "עם", "ישנים", "בואו", "והפיסו"]) ∧
    (eligible n 1 = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NewPriestsForIncenseAndOldForLimbs
