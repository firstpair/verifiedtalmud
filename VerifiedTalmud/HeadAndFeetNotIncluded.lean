import VerifiedTalmud.Catalog
/-! 18b:1–2. The first flag says the part is an endpoint of the range (the head or the feet), the second that the range is read inclusively. The verse about the leper is read exclusively. The festival runs from the fifteenth of the month to the twenty-first, both days included. -/
namespace Talmud.HeadAndFeetNotIncluded
open Catalog

def paragraph1 : List String := ["כענין", "שנאמר", "(ויקרא", "יג,", "יב)", "מראשו", "ועד", "רגליו", "ראשו", "ולא", "ראשו", "בכלל", "רגליו", "ולא", "רגליו", "בכלל"]
def paragraph2 : List String := ["ת\"ל", "(שמות", "יב,", "יח)", "עד", "יום", "האחד", "ועשרים", "לחודש", "בערב", "רבי", "אומר", "אינו", "צריך", "ראשון", "וראשון", "בכלל", "שביעי", "ושביעי", "בכלל"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustCover (isEndpoint inclusive : Bool) := !isEndpoint || inclusive
abbrev days (first last : Nat) : Nat := last + 1 - first

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 26).take 4 = ["רבי", "אומר", "אינו", "צריך"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 7 = ["מראשו", "ועד", "רגליו", "ראשו", "ולא", "ראשו", "בכלל"]) ∧
    (mustCover e false = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f l : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 30).take 6 = ["ראשון", "וראשון", "בכלל", "שביעי", "ושביעי", "בכלל"]) ∧
    (f = 15 → l = 21 → days f l = 7) := by
  refine ⟨by decide, ?_⟩
  unfold days
  omega

end Talmud.HeadAndFeetNotIncluded
