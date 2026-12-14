import VerifiedTalmud.Catalog
/-! 10a:10–12. The first flag marks damage to a disqualified consecrated ox and the second damage by a pit. Rabbi Yehuda is the tanna who holds a pit liable for vessels. The first flag marks trampling and the second that it is covered by “its way is to go and damage.” -/
namespace Talmud.OxAndPitNotListed
open Catalog

def paragraph10 : List String := ["מתקיף", "לה", "רב", "אשי", "ליתני", "חומר", "בשור", "מבבור", "שהשור", "חייב", "בו", "שור", "פסולי", "המוקדשין", "מה", "שאין", "כן", "בבור"]
def paragraph11 : List String := ["אי", "אמרת", "בשלמא", "רבנן", "היא", "איידי", "דשייר", "הך", "שייר", "נמי", "הך", "אלא", "אי", "אמרת", "ר'", "יהודה", "מאי", "שייר", "דהאי", "שייר"]
def paragraph12 : List String := ["שייר", "דש", "בנירו", "אי", "משום", "דש", "בנירו", "לאו", "שיורא", "הוא", "דהתנא", "שכן", "דרכו", "לילך", "ולהזיק:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev oxLiableExtra (disqualifiedConsecrated pit : Bool) := disqualifiedConsecrated && !pit
abbrev omitted (tramples coveredByGoing : Bool) := tramples && !coveredByGoing

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 1 = ["יהודה"]) else
  false

theorem textualCase (d p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 10 = ["שהשור", "חייב", "בו", "שור", "פסולי", "המוקדשין", "מה", "שאין", "כן", "בבור"]) ∧
    (oxLiableExtra d p = true ↔ d = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 5 = ["דהתנא", "שכן", "דרכו", "לילך", "ולהזיק:"]) ∧
    (omitted t true = false ∧ omitted t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OxAndPitNotListed
