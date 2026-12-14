import VerifiedTalmud.Catalog
/-! 84a:24–25. The first flag marks a person as the injured party, the second a person as the one who caused the damage. Damage to an ox is collected whoever caused it. It requires ordained judges, who are not found in Babylonia. -/
namespace Talmud.DamagesCollectedInBabylonia
open Catalog

def paragraph24 : List String := ["רבא", "לטעמיה", "דאמר", "רבא", "נזקי", "שור", "בשור", "ונזקי", "שור", "באדם", "גובין", "אותו", "בבבל", "נזקי", "אדם", "באדם", "ונזקי", "אדם", "בשור", "אין", "גובין", "אותו", "בבבל"]
def paragraph25 : List String := ["מ\"ש", "נזקי", "אדם", "באדם", "ונזקי", "אדם", "בשור", "דלא", "אלהים", "בעינן", "וליכא", "נזקי", "שור", "בשור", "ושור", "באדם", "נמי"]

def words : List String := paragraph24 ++ paragraph25
abbrev collectedInBabylonia (victimIsPerson damagerIsPerson : Bool) := !victimIsPerson || (!victimIsPerson && damagerIsPerson)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 3 = ["דאמר", "רבא", "נזקי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["נזקי", "שור", "בשור", "ונזקי", "שור", "באדם", "גובין", "אותו", "בבבל"]) ∧
    (collectedInBabylonia false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 30).take 4 = ["דלא", "אלהים", "בעינן", "וליכא"]) ∧
    (collectedInBabylonia true false = false ∧ collectedInBabylonia true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DamagesCollectedInBabylonia
