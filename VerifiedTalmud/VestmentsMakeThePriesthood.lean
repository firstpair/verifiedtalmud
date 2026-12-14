import VerifiedTalmud.Catalog
/-! 83b:12–13. By the verbal analogy of “desecration” from teruma, where the penalty is death; the second flag marks that analogy. While they wear the vestments their priesthood is upon them; without them they are like non-priests. The second flag marks the vestments. -/
namespace Talmud.VestmentsMakeThePriesthood
open Catalog

def paragraph12 : List String := ["ויליף", "חילול", "חילול", "מתרומה", "מה", "להלן", "במיתה", "אף", "כאן", "במיתה:"]
def paragraph13 : List String := ["ומחוסר", "בגדים", "מנלן", "אמר", "רבי", "אבהו", "אמר", "רבי", "יוחנן", "ומטו", "בה", "משמיה", "דרבי", "אלעזר", "בר'", "שמעון", "(שמות", "כט,", "ט)", "וחגרת", "אותם", "אבנט"]

def words : List String := paragraph12 ++ paragraph13
abbrev deathByHeaven (desecrates fromTeruma : Bool) := desecrates && fromTeruma
abbrev validService (priest wearsGarments : Bool) := priest && wearsGarments

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 15).take 3 = ["אבהו", "אמר", "רבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 2 = ["יוחנן", "ומטו"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 21).take 3 = ["משמיה", "דרבי", "אלעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 4).take 5 = ["מה", "להלן", "במיתה", "אף", "כאן"]) ∧
    (deathByHeaven true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 29).take 3 = ["וחגרת", "אותם", "אבנט"]) ∧
    (validService p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.VestmentsMakeThePriesthood
