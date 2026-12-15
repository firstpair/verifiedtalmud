import VerifiedTalmud.Catalog
/-! 67a:7–9. Represent the cited ritual criteria with an otherwise natural posture and no knot. Ordinary leaves the eyes free from either extreme. Knot denotes the specific single tied hair of Rabba bar Rav Huna’s statement. Only the cited tests are modeled. -/
namespace Talmud.OrdinaryPostureAndTheKnottedHair
open Catalog

def paragraph7 : List String := ["א\"ר", "יוחנן", "פתחה", "עיניה", "ביותר", "או", "עצמה", "עיניה", "ביותר", "לא", "עלתה", "לה", "טבילה"]
def paragraph8 : List String := ["אמר", "ריש", "לקיש", "האשה", "לא", "תטבול", "אלא", "דרך", "גדילתה", "כדתנן", "האיש", "נראה", "כעודר", "ומוסק", "זיתים", "אשה", "נראת", "כאורגת", "וכמניקה", "את", "בנה"]
def paragraph9 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "נימא", "אחת", "קשורה", "חוצצת"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
inductive Eyes where | wide | ordinary | tight deriving DecidableEq
abbrev passes (eyes : Eyes) (natural knot : Bool) := eyes == .ordinary && natural && !knot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 34).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (e : Eyes) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 2).take 11 = ["פתחה", "עיניה", "ביותר", "או", "עצמה", "עיניה", "ביותר", "לא", "עלתה", "לה", "טבילה"] ∧
     (words.drop 16).take 6 = ["האשה", "לא", "תטבול", "אלא", "דרך", "גדילתה"]) ∧
    (passes e true false = true ↔ e = .ordinary) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 39).take 4 = ["נימא", "אחת", "קשורה", "חוצצת"]) ∧
    (passes .ordinary n k = true ↔ n = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases k <;> decide

end Talmud.OrdinaryPostureAndTheKnottedHair
