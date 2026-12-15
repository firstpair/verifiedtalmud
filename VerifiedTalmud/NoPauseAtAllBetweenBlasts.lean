import VerifiedTalmud.Catalog
/-! 54a:1–2. Compare two possible objections to Rabbi Yohanan’s dispersed blasts within a day. Both reject the long interval. The strict reading excludes even a brief pause. The weaker reading rejects only the widely dispersed example. -/
namespace Talmud.NoPauseAtAllBetweenBlasts
open Catalog

def paragraph1 : List String := ["מהו", "דתימא", "אפילו", "כרבנן", "ולאפוקי", "מדרבי", "יוחנן", "דאמר", "שמע", "תשע", "תקיעות", "בתשע", "שעות", "ביום", "יצא", "קמ\"ל"]
def paragraph2 : List String := ["ואימא", "הכי", "נמי", "אם", "כן", "מאי", "ולא", "כלום:"]

def words : List String := paragraph1 ++ paragraph2
inductive Gap where | none | brief | hours deriving DecidableEq
abbrev strict (g : Gap) := g == .none
abbrev weaker (g : Gap) := g != .hours

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["מדרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 7 = ["שמע", "תשע", "תקיעות", "בתשע", "שעות", "ביום", "יצא"]) ∧
    (strict .hours = false ∧ weaker .hours = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Gap) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 5 = ["אם", "כן", "מאי", "ולא", "כלום:"]) ∧
    (strict g ≠ weaker g ↔ g = .brief) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.NoPauseAtAllBetweenBlasts
