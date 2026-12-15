import VerifiedTalmud.Catalog
/-! 155a:1–2. The flags are Rabbi Yoḥanan’s view, that the deed was ratified, and that witnesses attest the seller’s age. For Rabbi Yoḥanan ratifying the deed suffices; for Reish Lakish the buyers need witnesses to his age. The first flag says the family is contesting, the second that witnesses signed the deed. A family’s contest is no contest, for witnesses sign only for an adult. -/
namespace Talmud.ProvingTheSellerWasAnAdult
open Catalog

def paragraph1 : List String := ["הכי", "קאמר", "ליה", "רבי", "יוחנן", "לר'", "שמעון", "בן", "לקיש", "בשלמא", "לדידי", "דאמינא", "ראיה", "בקיום", "השטר", "היינו", "דמשכחת", "לה", "דנחתי", "לקוחות", "לנכסים", "אלא", "לדידך", "דאמרת", "ראיה", "בעדים", "היכי", "משכחת", "לה", "דנחתי", "לקוחות", "בנכסים"]
def paragraph2 : List String := ["אמר", "ליה", "מודינא", "לך", "בערער", "דבני", "משפחה", "דלאו", "ערער", "הוא", "מאי", "קאמרי", "קטן", "היה", "חזקה", "אין", "העדים", "חותמין", "על", "השטר", "אלא", "אם", "כן", "נעשה", "גדול"]

def words : List String := paragraph1 ++ paragraph2
abbrev buyersKeep (yochananView deedRatified ageWitnessed : Bool) : Bool := if yochananView then deedRatified else ageWitnessed
abbrev realContest (byFamily witnessesSigned : Bool) : Bool := !(byFamily && witnessesSigned)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 4 = ["דאמינא", "ראיה", "בקיום", "השטר"]) ∧
    (buyersKeep true r a = r ∧ buyersKeep false r a = a) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 47).take 10 = ["אין", "העדים", "חותמין", "על", "השטר", "אלא", "אם", "כן", "נעשה", "גדול"]) ∧
    (realContest true true = false ∧ realContest false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProvingTheSellerWasAnAdult
