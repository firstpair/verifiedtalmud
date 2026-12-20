import VerifiedTalmud.Catalog
/-! 31a:9. Take an ordinary sale as in the resolution distinguishing Shmuel’s high-demand case. To avoid receiving a benefit the buyer must overpay and the seller must charge less. Express the two requirements as positive margins. The two constraints on a single purchase oppose one another. Equality fails both strict tests. This explains the move outside the group without assuming that a counterparty will accept a loss. -/
namespace Talmud.TradeUnderReciprocalVows
open Catalog

def words : List String := ["מתני׳", "שאיני", "נהנה", "מישראל", "לוקח", "ביותר", "ומוכר", "בפחות", "שישראל", "נהנין", "לי", "לוקח", "בפחות", "ומוכר", "ביותר", "ואין", "שומעין", "לו", "שאיני", "נהנה", "להן", "והן", "לי", "יהנה", "לנוכרים"]
def context31ap10 : List String := ["גמ׳", "אמר", "שמואל", "הלוקח", "כלי", "מן", "האומן", "לבקרו", "ונאנס", "בידו", "חייב", "אלמא", "קסבר", "הנאת", "לוקח", "היא"]
def context31bp1 : List String := ["מתניתין", "בזבינא", "מיצעא", "ודשמואל", "בזבינא", "חריפא"]


def avoidsReceiving (price value : Nat) : Prop := value < price
def avoidsGiving (price value : Nat) : Prop := price < value

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context31ap10.drop 1).take 2 = ["אמר", "שמואל"]) else
  false

theorem directions (buy sell v : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (context31bp1.drop 0).take 6 = ["מתניתין", "בזבינא", "מיצעא", "ודשמואל", "בזבינא", "חריפא"] ∧
     (words.drop 4).take 4 = ["לוקח", "ביותר", "ומוכר", "בפחות"] ∧
     (words.drop 11).take 4 = ["לוקח", "בפחות", "ומוכר", "ביותר"]) ∧
    ((avoidsReceiving buy v ∧ avoidsGiving sell v) ↔ 0 < buy - v ∧ 0 < v - sell) := by
  refine ⟨by decide, ?_⟩
  unfold avoidsReceiving avoidsGiving
  omega

theorem reciprocal (p v : Nat) :
    ((context31bp1.drop 0).take 6 = ["מתניתין", "בזבינא", "מיצעא", "ודשמואל", "בזבינא", "חריפא"] ∧
     (words.drop 18).take 7 = ["שאיני", "נהנה", "להן", "והן", "לי", "יהנה", "לנוכרים"]) ∧
    (¬ (avoidsReceiving p v ∧ avoidsGiving p v) ∧ (¬ avoidsReceiving p v ∧ ¬ avoidsGiving p v ↔ p = v)) := by
  refine ⟨by decide, ?_⟩
  unfold avoidsReceiving avoidsGiving
  omega

end Talmud.TradeUnderReciprocalVows
