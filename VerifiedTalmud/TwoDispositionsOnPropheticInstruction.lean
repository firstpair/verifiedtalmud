import VerifiedTalmud.Catalog
/-! 16a:1. Rabbi Yohanan introduces this answer at 15b. The aligned explanation names Haggai, Zechariah and Malachi in the setting of Ezra and Nehemiah. True denotes eating and false burning. No individual prophet is assigned to either offering. This line gives the source of authority for both outcomes without saying which offering is identified by its position. -/
namespace Talmud.TwoDispositionsOnPropheticInstruction
open Catalog

def words : List String := ["על", "פי", "נביא", "נאכלת", "ועל", "פי", "נביא", "נשרפת:"]

abbrev opposite1599 (eatFirst eatSecond : Bool) := eatFirst != eatSecond
def inPassage (p : Person) : Bool := [«rabbi-yochanan-b-napacha»,«haggai»,«zechariah»,«malachi»,«ezra»,«nehemiah»].contains p

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     inPassage «ezra» = true ∧
     inPassage «nehemiah» = true ∧
     (words.drop 0).take 8 = ["על", "פי", "נביא", "נאכלת", "ועל", "פי", "נביא", "נשרפת:"]) ∧
    (opposite1599 a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     inPassage «ezra» = true ∧
     inPassage «nehemiah» = true ∧
     (words.drop 0).take 8 = ["על", "פי", "נביא", "נאכלת", "ועל", "פי", "נביא", "נשרפת:"]) ∧
    (opposite1599 a b = opposite1599 b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoDispositionsOnPropheticInstruction
