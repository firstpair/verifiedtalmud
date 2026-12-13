import VerifiedTalmud.Catalog
/-! 16b:7–8. The five-word report of bringing and reading the scroll occurs exactly twice. The second occurrence closes the corrected account. Suppose that all placement took place before a cutoff and discovery came afterward. The discovery must then be strictly later than placement. The revised wording allows these two events to be separated. -/
namespace Talmud.DimiAndTheSheetsAlreadyInPlace
open Catalog

def paragraph7 : List String := ["ומאי", "מעשה", "דכי", "אתא", "רב", "דימי", "אמר", "פעם", "אחת", "שכחו", "ולא", "הביאו", "ס\"ת", "מערב", "שבת", "למחר", "פירסו", "סדינין", "על", "גבי", "העמודים", "והביאו", "ספר", "תורה", "וקראו", "בו"]
def paragraph8 : List String := ["פירסו", "סלקא", "דעתך", "מהיכן", "הביאום", "בשבת", "אלא", "מצאו", "סדינין", "פרוסין", "על", "גבי", "העמודים", "והביאו", "ספר", "תורה", "וקראו", "בו"]

def words : List String := paragraph7 ++ paragraph8
def endPhrase := 21
def endsAt := (List.range words.length).filter fun i => (words.drop i).take 5 == (words.drop endPhrase).take 5

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 4).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 21).take 5 = ["והביאו", "ספר", "תורה", "וקראו", "בו"] ∧
     (words.drop 32).take 7 = ["אלא", "מצאו", "סדינין", "פרוסין", "על", "גבי", "העמודים"]) ∧
    (endsAt.length = 2 ∧ endsAt.getLast? = some (words.length-5)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (placed cutoff found : Nat) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 15).take 3 = ["למחר", "פירסו", "סדינין"] ∧
     (words.drop 29).take 3 = ["מהיכן", "הביאום", "בשבת"] ∧
     (words.drop 33).take 3 = ["מצאו", "סדינין", "פרוסין"]) ∧
    (placed < cutoff → cutoff ≤ found → placed < found ∧ found-placed ≥ found-cutoff+1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DimiAndTheSheetsAlreadyInPlace
