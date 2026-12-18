import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ProvincialDowry
open Catalog

/- SOURCE: Ketubot 67a:11–12.
MODELING: Abaye identifies fifty provincial dinars. Use the English witness’s conversion of eight provincial units per standard dinar. Model only the minimum, without a top-up for individual dignity. -/

def minimum (reading : Option Person) (n : Nat) :=
  if reading=some abaye then 50*n else 400*n

def attribution12 : List String := ["גמ׳", "אמר", "אביי", "חמשים", "זוזי", "פשיטי", "ממאי", "מדקתני", "סיפא", "אם", "יש", "בכיס", "מפרנסין", "אותה", "לפי", "כבודה", "ואמרינן", "מאי", "כיס", "אמר", "רחבה", "ארנקי", "של", "צדקה", "ואי", "סלקא", "דעתין", "חמשים", "זוזי", "ממש", "אם", "יש", "בכיס", "כמה", "יהבינן", "לה", "אלא", "שמע", "מינה", "חמשים", "זוזי", "פשיטי"]

def participant (p : Person) : Bool :=
  if p = «rahava» then decide ((attribution12.drop 20).take 1 = ["רחבה"]) else
  false

theorem difference (n b : Nat) : (participant «rahava» = true) ∧
    ((minimum (some abaye) n ≤ b ∧ b < minimum none n) ↔ 50*n≤b ∧ b<400*n) := by
  refine ⟨by decide, ?_⟩
  simp [minimum]

theorem coins (n : Nat) : (participant «rahava» = true) ∧
    (minimum (some abaye) 1 ≤ 8*n ↔ 7≤n) := by
  refine ⟨by decide, ?_⟩
  simp [minimum] <;> omega

theorem pool (n : Nat) : (participant «rahava» = true) ∧
    (minimum (some abaye) 2 ≤ 8*n ↔ 13≤n) := by
  refine ⟨by decide, ?_⟩
  simp [minimum] <;> omega

end Talmud.ProvincialDowry
