import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18a:4–5. The first flag marks an animal of a guilt offering, the second a substitute. The guilt offering is sacrificed, its substitute is not. The flags mark a guilt offering consigned to grazing and slaughter without stated purpose. With both it is fit as a burnt offering. -/
namespace Talmud.GuiltOfferingSentToGraze
open Catalog

def paragraph4 : List String := ["ר\"ע", "אומר", "אינו", "צריך", "כו'", "הוא", "קרב", "ואין", "תמורתו", "קריבה", "ל\"ל", "קרא", "והא", "הילכתא", "גמירי", "לה"]
def paragraph5 : List String := ["אין", "ה\"נ", "אלא", "קרא", "ל\"ל", "מיבעי", "ליה", "לכדרב", "הונא", "דאמר", "רב", "הונא", "אשם", "שניתק", "לרעייה", "ושחטו", "סתם", "כשר", "לשם", "עולה"]

def words : List String := paragraph4 ++ paragraph5
abbrev offered (fromGuilt isSubstitute : Bool) := fromGuilt && !isSubstitute
abbrev fitAsBurnt (consigned unspecified : Bool) := consigned && unspecified

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 25).take 4 = ["דאמר", "רב", "הונא", "אשם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((paragraph4.drop 0).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (g : Bool) :
    (participant «rabbi-akiva» = true) ∧
    ((inPassage «rav-huna» = true ∧
     (words.drop 5).take 5 = ["הוא", "קרב", "ואין", "תמורתו", "קריבה"]) ∧
    (offered g true = false ∧ offered true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (participant «rabbi-akiva» = true) ∧
    ((inPassage «rav-huna» = true ∧
     (words.drop 28).take 8 = ["אשם", "שניתק", "לרעייה", "ושחטו", "סתם", "כשר", "לשם", "עולה"]) ∧
    (fitAsBurnt true true = true ∧ fitAsBurnt false s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GuiltOfferingSentToGraze
