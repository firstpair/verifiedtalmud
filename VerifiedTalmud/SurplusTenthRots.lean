import VerifiedTalmud.Catalog
/-! 108a:11. Let t be the required amount and g the amount supplied, in one measure. Take the ephah as ten equal tenths. -/
namespace Talmud.SurplusTenthRots
open Catalog

def words : List String := ["ורבי", "אושעיא", "מאי", "טעמא", "לא", "אמר", "כשמואל", "סבר", "לה", "כמאן", "דאמר", "מותר", "של", "עשירית", "האיפה", "של", "כהן", "גדול", "ירקב", "דתניא", "מותר", "מנחת", "נדבה", "מותר", "מנחה", "ירקב"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 1).take 1 = ["אושעיא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["כשמואל"]) else
  false

theorem textualCase (t g : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 8 = ["מותר", "של", "עשירית", "האיפה", "של", "כהן", "גדול", "ירקב"]) ∧
    (t ≤ g → (g - t) + t = g) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e t : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 2 = ["עשירית", "האיפה"]) ∧
    (e = 10*t → e - t = 9*t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SurplusTenthRots
