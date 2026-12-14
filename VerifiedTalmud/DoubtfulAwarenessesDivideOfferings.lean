import VerifiedTalmud.Catalog
/-! 19b:7–8. He reads the mishna as teaching that even doubtful awarenesses divide sin-offerings; the second flag marks a sin-offering. Certain awarenesses divide sin-offerings and doubtful ones divide provisional guilt-offerings; a doubtful awareness divides a sin-offering only if the second flag is false. -/
namespace Talmud.DoubtfulAwarenessesDivideOfferings
open Catalog

def paragraph7 : List String := ["ואמר", "ריש", "לקיש", "כאן", "שנה", "רבי", "ידיעות", "ספיקות", "מתחלקות", "לחטאות"]
def paragraph8 : List String := ["ורבי", "יוחנן", "אמר", "כשם", "שידיעות", "ודאי", "בעלמא", "מתחלקות", "לחטאות", "כך", "ידיעות", "ספק", "מתחלקות", "לאשמות"]

def words : List String := paragraph7 ++ paragraph8
abbrev dividesLakish (certain forSinOffering : Bool) := forSinOffering
abbrev dividesYochanan (certain forSinOffering : Bool) := certain == forSinOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 3 = ["לקיש", "כאן", "שנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 4 = ["ורבי", "יוחנן", "אמר", "כשם"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["ידיעות", "ספיקות", "מתחלקות", "לחטאות"]) ∧
    (dividesLakish c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 5 = ["כך", "ידיעות", "ספק", "מתחלקות", "לאשמות"]) ∧
    (dividesYochanan false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DoubtfulAwarenessesDivideOfferings
