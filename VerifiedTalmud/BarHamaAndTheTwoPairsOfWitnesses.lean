import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:21. Separate Bar Ḥama from the investigator identified by the exilarch. Count only the original witnesses. The second pair challenges one of them. Do not assume the challenge prevails. -/
namespace Talmud.BarHamaAndTheTwoPairsOfWitnesses
open Catalog

def words : List String := ["כי", "הא", "דבר", "חמא", "קטל", "נפשא", "אמר", "ליה", "ריש", "גלותא", "לרב", "אבא", "בר", "יעקב", "פוק", "עיין", "בה", "אי", "ודאי", "קטל", "ליכהיוהו", "לעיניה", "אתו", "תרי", "סהדי", "אסהידו", "ביה", "דודאי", "קטל", "אזל", "איהו", "אייתי", "תרי", "סהדי", "אסהידו", "ביה", "בחד", "מהנך", "חד", "אמר", "קמאי", "דידי", "גנב", "קבא", "דחושלא", "וחד", "אמר", "קמאי", "דידי", "גנב"]

abbrev parties := («bar-hama-sanhedrin»,«rabbi-abba-b-yaakov»)
abbrev remainingWitnesses (challengeSucceeds : Bool) := 2 - (if challengeSucceeds then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «bar-hama-sanhedrin» then decide ((words.drop 2).take 2 = ["דבר", "חמא"]) else
  if p = «rabbi-abba-b-yaakov» then decide ((words.drop 10).take 4 = ["לרב", "אבא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «bar-hama-sanhedrin» = true ∧
     inPassage «rabbi-abba-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["כי", "הא", "דבר", "חמא"] ∧
     (words.drop 6).take 11 = ["אמר", "ליה", "ריש", "גלותא", "לרב", "אבא", "בר", "יעקב", "פוק", "עיין", "בה"]) ∧
    (parties = («bar-hama-sanhedrin»,«rabbi-abba-b-yaakov») ∧ «bar-hama-sanhedrin» ≠ «rabbi-abba-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «bar-hama-sanhedrin» = true ∧
     inPassage «rabbi-abba-b-yaakov» = true ∧
     (words.drop 22).take 5 = ["אתו", "תרי", "סהדי", "אסהידו", "ביה"] ∧
     (words.drop 31).take 7 = ["אייתי", "תרי", "סהדי", "אסהידו", "ביה", "בחד", "מהנך"]) ∧
    (remainingWitnesses c < 2 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BarHamaAndTheTwoPairsOfWitnesses
