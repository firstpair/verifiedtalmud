import VerifiedTalmud.Catalog
/-! 63a:1–2. Three to one. Anywhere in the courtyard. -/
namespace Talmud.RampsThreeCubitsPerCubit
open Catalog

def paragraph1 : List String := ["אמר", "רמי", "בר", "חמא", "כל", "כבשי", "כבשים", "שלש", "אמות", "לאמה", "חוץ", "מכבשו", "של", "מזבח", "שהיה", "שלש", "אמות", "ומחצה", "ואצבע", "ושליש", "אצבע", "בזכרותא:"]
def paragraph2 : List String := ["מתני׳", "מנחות", "היו", "נקמצות", "בכל", "מקום", "בעזרה", "ונאכלות", "לפנים", "מן", "הקלעים", "לזכרי", "כהונה", "בכל", "מאכל", "ליום", "ולילה", "עד", "חצות:"]

def words : List String := paragraph1 ++ paragraph2
abbrev ratio4285 : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 6 = ["כל", "כבשי", "כבשים", "שלש", "אמות", "לאמה"]) ∧
    (ratio4285 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 23).take 6 = ["מנחות", "היו", "נקמצות", "בכל", "מקום", "בעזרה"]) ∧
    (ratio4285 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RampsThreeCubitsPerCubit
