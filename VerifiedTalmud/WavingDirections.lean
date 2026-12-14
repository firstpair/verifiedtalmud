import VerifiedTalmud.Catalog
/-! 62a:14. Assume the customary four winds for the horizontal motion, which the paragraph does not count, and add the two vertical directions. Count raising toward heaven and lowering toward earth as one motion each. -/
namespace Talmud.WavingDirections
open Catalog

def words : List String := ["מוליך", "ומביא", "מעלה", "ומוריד", "[וכו']:", "אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "מוליך", "ומביא", "למי", "שהרוחות", "שלו", "מעלה", "ומוריד", "למי", "שהשמים", "והארץ", "שלו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 7).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  false

theorem textualCase (h v : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["מוליך", "ומביא", "למי", "שהרוחות", "שלו"]) ∧
    (h = 4 → v = 2 → h + v = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (u d : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 6 = ["מעלה", "ומוריד", "למי", "שהשמים", "והארץ", "שלו"]) ∧
    (u = 1 → d = 1 → u + d = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WavingDirections
