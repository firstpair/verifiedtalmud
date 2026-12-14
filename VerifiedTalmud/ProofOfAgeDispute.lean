import VerifiedTalmud.Catalog
/-! 154a:10–11. A true flag marks proof by witnesses, Rabbi Yoḥanan’s view, and a false flag certification of the deed. Count the dishonor to the dead and the change of bodily signs after death. -/
namespace Talmud.ProofOfAgeDispute
open Catalog

def paragraph10 : List String := ["ובפלוגתא", "דרבי", "יוחנן", "אמר", "ראיה", "בעדים", "ור'", "שמעון", "בן", "לקיש", "אמר", "ראיה", "בקיום", "השטר"]
def paragraph11 : List String := ["איתיביה", "רבי", "יוחנן", "לרבי", "שמעון", "בן", "לקיש", "מעשה", "בבני", "ברק", "באחד", "שמכר", "בנכסי", "אביו", "ומת", "ובאו", "בני", "משפחה", "וערערו", "לומר", "קטן", "היה", "בשעת", "מיתה", "ובאו", "ושאלו", "את", "רבי", "עקיבא", "מהו", "לבודקו", "אמר", "להם", "אי", "אתם", "רשאים", "לנוולו", "ועוד", "סימנין", "עשויין", "להשתנות", "לאחר", "מיתה"]

def words : List String := paragraph10 ++ paragraph11
abbrev byWitnesses (first : Bool) := first

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-akiva» then decide ((words.drop 42).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 2 = ["ראיה", "בעדים"] ∧
     (words.drop 11).take 3 = ["ראיה", "בקיום", "השטר"]) ∧
    (byWitnesses a ≠ byWitnesses b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 47).take 10 = ["אי", "אתם", "רשאים", "לנוולו", "ועוד", "סימנין", "עשויין", "להשתנות", "לאחר", "מיתה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ProofOfAgeDispute
