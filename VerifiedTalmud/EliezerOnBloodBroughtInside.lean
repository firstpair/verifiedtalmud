import VerifiedTalmud.Catalog
/-! 10b:10–11. If the blood of a sin offering entered the innermost sanctum it is disqualified. The flags mark blood brought inside, a sin offering, and Rabbi Eliezer’s view. Rabbi Eliezer holds that a guilt offering whose blood entered inside is also disqualified, so this is no distinction for him. -/
namespace Talmud.EliezerOnBloodBroughtInside
open Catalog

def paragraph10 : List String := ["שאם", "נכנס", "דמה", "[לפני]", "ולפנים", "פסולה"]
def paragraph11 : List String := ["אית", "ליה", "לרבי", "אליעזר", "אף", "האשם"]

def words : List String := paragraph10 ++ paragraph11
abbrev disqualified (enteredInside isSinOffering eliezer : Bool) : Bool := enteredInside && (isSinOffering || eliezer)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 2 = ["ולפנים", "פסולה"]) ∧
    (disqualified true true false = true ∧ disqualified false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 6 = ["אית", "ליה", "לרבי", "אליעזר", "אף", "האשם"]) ∧
    (disqualified true s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EliezerOnBloodBroughtInside
