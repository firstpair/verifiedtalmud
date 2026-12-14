import VerifiedTalmud.Catalog
/-! 117b:8–10. The first flag says the offering is a burnt or peace offering, the second that it is a sin or guilt offering. Rabbi Meir and the Rabbis disagree only about the first kind; sin and guilt offerings are obligations and all agree they are not brought. “Every man whatever is right in his own eyes”: an individual brings what is right, voluntary offerings, but not obligations, while the public brings even obligations. The first flag says the offering is communal, the second that it is obligatory. -/
namespace Talmud.ShmuelNaziriteBamaDispute
open Catalog

def paragraph8 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "שמואל", "מחלוקת", "בעולה", "ושלמים", "אבל", "בחטאת", "ואשם", "דברי", "הכל", "חובות", "נינהו", "ולא", "קרבי"]
def paragraph9 : List String := ["אמר", "מר", "וחכמים", "אומרים", "כל", "שהצבור", "מקריבין", "באהל", "וכו'"]
def paragraph10 : List String := ["מאי", "טעמייהו", "דרבנן", "אמר", "קרא", "(שופטים", "יז,", "ו)", "איש", "הישר", "בעיניו", "יעשה", "איש", "ישרות", "הוא", "דליקרוב", "חובות", "לא", "ליקרוב", "וצבור", "אפי'", "חובות", "ליקרוב"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev disputed (burntOrPeace sinOrGuilt : Bool) : Bool := burntOrPeace && !sinOrGuilt
abbrev mayOfferOnGreatBama (isPublic isObligation : Bool) : Bool := isPublic || !isObligation

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 3 = ["אמר", "שמואל", "מחלוקת"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 12 = ["מחלוקת", "בעולה", "ושלמים", "אבל", "בחטאת", "ואשם", "דברי", "הכל", "חובות", "נינהו", "ולא", "קרבי"]) ∧
    (disputed true false = true ∧ disputed b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 11 = ["איש", "ישרות", "הוא", "דליקרוב", "חובות", "לא", "ליקרוב", "וצבור", "אפי'", "חובות", "ליקרוב"]) ∧
    (mayOfferOnGreatBama false true = false ∧ mayOfferOnGreatBama true o = true ∧ mayOfferOnGreatBama false false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ShmuelNaziriteBamaDispute
