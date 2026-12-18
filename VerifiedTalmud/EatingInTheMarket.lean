import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40b:13. The Mishnah adds proper conduct to Scripture and Mishnah, so the model has three flags; a person lacking all three is meant. The second flag marks the ruling that follows “some say”. -/
namespace Talmud.EatingInTheMarket
open Catalog

def words : List String := ["כל", "שאינו", "לא", "במקרא", "ולא", "במשנה", "א\"ר", "יוחנן", "ופסול", "לעדות", "ת\"ר", "האוכל", "בשוק", "הרי", "זה", "דומה", "לכלב", "ויש", "אומרים", "פסול", "לעדות", "אמר", "רב", "אידי", "בר", "אבין", "הלכה", "כיש", "אומרים"]

abbrev outsideSociety (scripture mishna conduct : Bool) := !scripture && !mishna && !conduct
abbrev unfitWitness (eatsInMarket someSayFollowed : Bool) := eatsInMarket && someSayFollowed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["יוחנן", "ופסול", "לעדות"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((words.drop 22).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  false

theorem textualCase (s m c : Bool) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["כל", "שאינו", "לא", "במקרא", "ולא", "במשנה"]) ∧
    (outsideSociety s m c = true ↔ s = false ∧ m = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> cases c <;> decide

theorem consequence (f : Bool) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["האוכל", "בשוק", "הרי", "זה", "דומה", "לכלב"]) ∧
    (unfitWitness true f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EatingInTheMarket
