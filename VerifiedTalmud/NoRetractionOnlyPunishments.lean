import VerifiedTalmud.Catalog
/-! 80a:9. The flags mark that the age ruling concerns punishments and that it concerns ḥalitza. Rabbi Elazar (ben Pedat, the Amora) says Rabbi Eliezer never retracted, because that ruling was never about ḥalitza. Same flags. The ruling was taught for punishments. -/
namespace Talmud.NoRetractionOnlyPunishments
open Catalog

def words : List String := ["רבי", "אלעזר", "אומר", "לעולם", "לא", "הדר", "ביה", "וכי", "תנן", "ההיא", "לעונשין"]

abbrev ruleFor (punishments halitza : Bool) : Bool := punishments && !halitza

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (p h : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 4 = ["לעולם", "לא", "הדר", "ביה"]) ∧
    (ruleFor p h = true → h = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

theorem consequence (p h : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 4 = ["וכי", "תנן", "ההיא", "לעונשין"]) ∧
    (ruleFor p h = true → p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

end Talmud.NoRetractionOnlyPunishments
