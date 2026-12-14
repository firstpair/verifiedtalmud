import VerifiedTalmud.Catalog
/-! 51a:4–6. The flag marks landed property; Rabbi allows both kinds. The flags mark a daughter as claimant and sons as holders. Every other pairing is allowed for movables. -/
namespace Talmud.MovablesFromSonsAndDaughters
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "אחד", "נכסים", "שיש", "להן", "אחריות", "ואחד", "נכסים", "שאין", "להן", "אחריות", "מוציאין", "למזון", "אשה", "ולבנות", "דברי", "רבי", "רבי", "שמעון", "בן", "אלעזר", "אומר", "נכסים", "שיש", "להן", "אחריות", "מוציאין", "לבנות", "מן", "הבנים", "ולבנות", "מן", "הבנות", "ולבנים", "מן", "הבנים"]
def paragraph5 : List String := ["ולבנים", "מן", "הבנות", "בנכסים", "מרובין", "אבל", "לא", "לבנים", "מן", "הבנות", "בנכסים", "מועטין"]
def paragraph6 : List String := ["נכסים", "שאין", "להן", "אחריות", "מוציאין", "לבנים", "מן", "הבנים", "ולבנות", "מן", "הבנות", "ולבנים", "מן", "הבנות", "אבל", "לא", "לבנות", "מן", "הבנים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev rabbiTakes (landed : Bool) := landed || !landed
abbrev takenFromMovables (claimantDaughter holderSon : Bool) := !(claimantDaughter && holderSon)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 16).take 2 = ["דברי", "רבי"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 19).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 2).take 14 = ["אחד", "נכסים", "שיש", "להן", "אחריות", "ואחד", "נכסים", "שאין", "להן", "אחריות", "מוציאין", "למזון", "אשה", "ולבנות"]) ∧
    (rabbiTakes l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 63).take 5 = ["אבל", "לא", "לבנות", "מן", "הבנים"]) ∧
    (takenFromMovables d true = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MovablesFromSonsAndDaughters
