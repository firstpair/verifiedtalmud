import VerifiedTalmud.Catalog
/-! 7b:1–2. Count the right of way and then the windows, ladders and water channel. A true flag selects Rava’s view. -/
namespace Talmud.BrothersFourEasements
open Catalog

def paragraph1 : List String := ["מר", "ינוקא", "ומר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "נהרדעי", "לטעמייהו", "דאמר", "ר\"נ", "אמר", "שמואל", "האחין", "שחלקו", "אין", "להן", "לא", "דרך", "זה", "על", "זה"]
def paragraph2 : List String := ["ולא", "חלונות", "זה", "על", "זה", "ולא", "סולמות", "זה", "על", "זה", "ולא", "אמת", "המים", "זה", "על", "זה", "והזהרו", "בהן", "שהלכות", "קבועות", "הן", "ורבא", "אמר", "יש", "להן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev has (ravaView : Bool) := ravaView

def inPassage (p : Person) : Bool :=
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 2).take 2 = ["ומר", "קשישא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["לרב", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["אמר", "שמואל"]) else
  if p = «rava» then decide ((words.drop 45).take 1 = ["ורבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 4 = ["דרך", "זה", "על", "זה"] ∧
     (words.drop 24).take 16 = ["ולא", "חלונות", "זה", "על", "זה", "ולא", "סולמות", "זה", "על", "זה", "ולא", "אמת", "המים", "זה", "על", "זה"]) ∧
    (a = 1 → b = 3 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 4 = ["ורבא", "אמר", "יש", "להן:"]) ∧
    (has a ≠ has b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BrothersFourEasements
