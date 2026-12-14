import VerifiedTalmud.Catalog
/-! 14b:4. The first flag marks Rabbi Elazar’s version of the mishna and the second the time when private altars were permitted. As the mishna is taught, one who slaughters them outside is exempt. He teaches liable and sets the mishna in the time of private altars. Rabbi Elazar is taken as the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.ElazarReadsLiableOutside
open Catalog

def words : List String := ["והשוחטן", "בחוץ", "פטור:", "רבי", "אלעזר", "מתני", "חייב", "ומוקי", "לה", "בבמת", "יחיד"]

abbrev liableOutside (elazarReading privateAltarTime : Bool) := elazarReading && privateAltarTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 3 = ["רבי", "אלעזר", "מתני"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 3 = ["והשוחטן", "בחוץ", "פטור:"]) ∧
    (liableOutside false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 8 = ["רבי", "אלעזר", "מתני", "חייב", "ומוקי", "לה", "בבמת", "יחיד"]) ∧
    (liableOutside true p = p ∧ (liableOutside e p = true ↔ e = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.ElazarReadsLiableOutside
