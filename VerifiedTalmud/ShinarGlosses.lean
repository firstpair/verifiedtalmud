import VerifiedTalmud.Catalog
/-! 44a:11. Compare both glosses of the single mantle in the verse. Each begins two tokens after its speaker. -/
namespace Talmud.ShinarGlosses
open Catalog

def words : List String := ["רב", "אמר", "איצטלא", "דמילתא", "ושמואל", "אמר", "סרבלא", "דצריפא"]

def gloss (p : Person) :=
  if p = «rav» then (words.drop 2).take 2 else if p = «shmuel-(amora)» then words.drop 6 else []
theorem pair : gloss «rav» = ["איצטלא","דמילתא"] ∧ gloss «shmuel-(amora)» = ["סרבלא","דצריפא"] := by decide
theorem separate (x : String) : x ∈ gloss «rav» → x ∉ gloss «shmuel-(amora)» := by
  rw [pair.1,pair.2]
  simp; grind
theorem decode (p : Person) : (gloss p).length = 2 ↔ p = «rav» ∨ p = «shmuel-(amora)» := by
  by_cases h : p = «rav» <;> by_cases k : p = «shmuel-(amora)» <;> simp_all [gloss,words]

end Talmud.ShinarGlosses
