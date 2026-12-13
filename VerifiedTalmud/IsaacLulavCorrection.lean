import VerifiedTalmud.Catalog
/-! 46a:7. Compare the wording of the blessing only. The correction removes the first day from the elders formula for Rabbi Isaac. Restrict to the seven days. False represents the lulav formula for either of these two speakers. -/
namespace Talmud.IsaacLulavCorrection
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מצות", "לולב", "כל", "שבעה", "ור'", "יהושע", "בן", "לוי", "אמר", "יום", "ראשון", "מצות", "לולב", "מכאן", "ואילך", "מצות", "זקנים", "ורבי", "יצחק", "אמר", "כל", "יומא", "מצות", "זקנים", "ואפילו", "יום", "ראשון", "והא", "קיימא", "לן", "דיום", "ראשון", "דאורייתא", "אימא", "בר", "מיום", "ראשון", "אי", "הכי", "היינו", "דרבי", "יהושע", "בן", "לוי", "אימא", "וכן", "אמר", "רבי", "יצחק"]

def elders (p : Person) (day : Nat) := (p = «rabbi-yehoshua-b-levi» ∨ p = «rabbi-yitzhak») ∧ 1 < day ∧ day ≤ 7

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 12).take 1 = ["לוי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 23).take 1 = ["יצחק"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 38).take 4 = ["אימא", "בר", "מיום", "ראשון"] ∧
     (words.drop 50).take 4 = ["וכן", "אמר", "רבי", "יצחק"]) ∧
    (elders «rabbi-yehoshua-b-levi» d ↔ elders «rabbi-yitzhak» d) := by
  refine ⟨by decide, ?_⟩
  simp [elders]

theorem consequence (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 5).take 4 = ["מצות", "לולב", "כל", "שבעה"] ∧
     (words.drop 14).take 8 = ["יום", "ראשון", "מצות", "לולב", "מכאן", "ואילך", "מצות", "זקנים"]) ∧
    (1 ≤ d → d ≤ 7 → ((elders «shmuel-(amora)» d ↔ elders «rabbi-yehoshua-b-levi» d) ↔ d = 1)) := by
  refine ⟨by decide, ?_⟩
  intro lo hi
  have h : ¬ («shmuel-(amora)» = «rabbi-yehoshua-b-levi» ∨ «shmuel-(amora)» = «rabbi-yitzhak») := by decide
  simp [elders, h, hi] <;> omega

end Talmud.IsaacLulavCorrection
