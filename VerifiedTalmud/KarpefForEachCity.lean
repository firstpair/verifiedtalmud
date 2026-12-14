import VerifiedTalmud.Catalog
/-! 57a:15–17. Rav Huna reads the Rabbis’ clause as the principle of a karpef: each city receives its own. Lengths are in thirds of a cubit, so a karpef of seventy and two thirds cubits is 212. Each city has seventy cubits and a remainder, read as seventy and two thirds. Measured in thirds of a cubit, a gap within both allowances is at most 141 and one third cubits. -/
namespace Talmud.KarpefForEachCity
open Catalog

def paragraph15 : List String := ["תנן", "וחכמים", "אומרים", "לא", "אמרו", "קרפף", "אלא", "בין", "ב'", "עיירות", "תיובתא", "דרב", "הונא"]
def paragraph16 : List String := ["אמר", "לך", "רב", "הונא", "מאי", "קרפף", "תורת", "קרפף", "ולעולם", "קרפף", "לזו", "וקרפף", "לזו"]
def paragraph17 : List String := ["ה\"נ", "מסתברא", "מדקתני", "סיפא", "אם", "יש", "לזו", "ע'", "אמה", "ושיריים", "ולזו", "ע'", "אמה", "ושיריים", "עושה", "קרפף", "לשתיהן", "להיות", "אחד", "שמע", "מינה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev gapAllowed (karpefA karpefB : Nat) : Nat := karpefA + karpefB

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 15).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 22).take 4 = ["קרפף", "לזו", "וקרפף", "לזו"]) ∧
    (gapAllowed a b = a + b ∧ (a = 212 → b = 212 → gapAllowed a b = 424)) := by
  refine ⟨by decide, ?_⟩
  unfold gapAllowed
  omega

theorem consequence (g : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 30).take 10 = ["אם", "יש", "לזו", "ע'", "אמה", "ושיריים", "ולזו", "ע'", "אמה", "ושיריים"]) ∧
    (g ≤ gapAllowed 212 212 → g ≤ 3 * 141 + 1) := by
  refine ⟨by decide, ?_⟩
  unfold gapAllowed
  omega

end Talmud.KarpefForEachCity
