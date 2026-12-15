import VerifiedTalmud.Catalog
/-! 56b:3–4. The city gains four hundred cubits and the limits eight hundred, together one thousand two hundred. The definitions use the diagonal of a square as 1.4 times its side. In a round city two thousand cubits across: squaring it adds four hundred cubits at the corner. -/
namespace Talmud.SquaringTheCityCorners
open Catalog

def paragraph3 : List String := ["נמצאת", "העיר", "משתכרת", "ארבע", "מאות", "אמות", "לכאן", "וארבע", "מאות", "אמות", "לכאן", "נמצאו", "תחומין", "משתכרין", "ח'", "מאות", "אמות", "לכאן", "ושמונה", "מאות", "לכאן", "נמצאו", "העיר", "ותחומין", "משתכרין", "אלף", "ומאתים", "לכאן", "ואלף", "ומאתים", "לכאן"]
def paragraph4 : List String := ["אמר", "אביי", "ומשכחת", "לה", "במתא", "דהויא", "תרי", "אלפי", "אתרי", "אלפי"]

def words : List String := paragraph3 ++ paragraph4
abbrev cornerGain (side : Nat) : Nat := (side * 14 / 10 - side) / 2
abbrev boardGain (side : Nat) : Nat := side * 14 / 10 - side
abbrev bothGain (city limits : Nat) : Nat := city + limits

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 31).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 7 = ["נמצאו", "העיר", "ותחומין", "משתכרין", "אלף", "ומאתים", "לכאן"]) ∧
    (bothGain (cornerGain 2000) (boardGain 2000) = 1200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 35).take 6 = ["במתא", "דהויא", "תרי", "אלפי", "אתרי", "אלפי"]) ∧
    (cornerGain 2000 = 400 ∧ boardGain 2000 = 800) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SquaringTheCityCorners
