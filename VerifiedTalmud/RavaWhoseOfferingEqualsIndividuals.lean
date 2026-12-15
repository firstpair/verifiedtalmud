import VerifiedTalmud.Catalog
/-! 9b:5. Read: one whose sin-offering equals that of individuals, namely the congregation. The first flag is that the sinners are the congregation; the second that they acted on a court ruling. The anointed priest too equals the congregation for the other mitzvot of the year. The first flag is that the sinners are the congregation; the second that they acted on a court ruling. -/
namespace Talmud.RavaWhoseOfferingEqualsIndividuals
open Catalog

def words : List String := ["משיח", "נמי", "הא", "שוה", "בשאר", "מצות", "דשנה", "אלא", "אמר", "רבא", "אימא", "הכי", "מי", "שחטאתו", "שוה", "ליחידים", "ומאי", "ניהו", "קהל:"]

abbrev equalsIndividuals (congregation byCourtRuling : Bool) : Bool := congregation && !byCourtRuling

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 9 = ["אלא", "אמר", "רבא", "אימא", "הכי", "מי", "שחטאתו", "שוה", "ליחידים"]) ∧
    (equalsIndividuals true false = true ∧ equalsIndividuals c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["משיח", "נמי", "הא", "שוה", "בשאר", "מצות", "דשנה"]) ∧
    (equalsIndividuals false r = false ∧ equalsIndividuals true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavaWhoseOfferingEqualsIndividuals
