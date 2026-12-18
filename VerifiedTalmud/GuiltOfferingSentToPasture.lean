import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 112a:8–9. The flag marks a male animal, as a burnt offering must be. A guilt offering is male. A sin offering is female. -/
namespace Talmud.GuiltOfferingSentToPasture
open Catalog

def paragraph8 : List String := ["וכדרב", "הונא", "אמר", "רב", "דאמר", "רב", "הונא", "אמר", "רב", "אשם", "שניתק", "לרעייה", "ושחטו", "סתם", "כשר", "לעולה"]
def paragraph9 : List String := ["מי", "דמי", "התם", "אשם", "זכר", "ועולה", "זכר", "אבל", "חטאת", "נקבה", "היא", "א\"ר", "חייא", "מיוסתיניא", "בשעיר", "נשיא:"]

def words : List String := paragraph8 ++ paragraph9
abbrev fitAsBurnt (male : Bool) := male

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 2).take 2 = ["אמר", "רב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-hiyya-of-yustinya» then decide ((paragraph9.drop 12).take 2 = ["חייא", "מיוסתיניא"]) else
  false

theorem textualCase (x : Bool) :
    (participant «rabbi-hiyya-of-yustinya» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 7 = ["אשם", "שניתק", "לרעייה", "ושחטו", "סתם", "כשר", "לעולה"]) ∧
    (fitAsBurnt true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (m : Bool) :
    (participant «rabbi-hiyya-of-yustinya» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 9 = ["התם", "אשם", "זכר", "ועולה", "זכר", "אבל", "חטאת", "נקבה", "היא"]) ∧
    (fitAsBurnt m = false ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GuiltOfferingSentToPasture
