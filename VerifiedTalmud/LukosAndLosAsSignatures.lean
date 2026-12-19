import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:14. The question continues on 11b. Rabbi Yoḥanan reports approval in the Lukos and Los cases. A report limited to those signatures does not decide a shared name. Catalog entries mark the reported names alone. The inference at 11b:2 depends on a distinctive name. Treat this as a ground for recognition in the local case, with no finding about anyone’s identity or the separate foreign case. -/
namespace Talmud.LukosAndLosAsSignatures
open Catalog

def words : List String := ["בעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן"]

def context11ap14 : List String := ["בעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן"]
def context11bp1 : List String := ["עדים", "החתומין", "על", "הגט", "ושמותן", "כשמות", "עובדי", "כוכבים", "מהו", "אמר", "ליה", "לא", "בא", "לידינו", "אלא", "לוקוס", "ולוס", "והכשרנו"]
def context11bp2 : List String := ["ודוקא", "לוקוס", "ולוס", "דלא", "שכיחי", "ישראל", "דמסקי", "בשמהתייהו", "אבל", "שמהתא", "אחריני", "דשכיחי", "ישראל", "דמסקי", "בשמהתייהו", "לא"]
inductive Signature where
  | lukos | los | shared
  deriving DecidableEq
def reported (s : Signature) := s == .lukos || s == .los
def inferred (localCase uncommon : Bool) := localCase && uncommon
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context11ap14.drop 2).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context11ap14.drop 4).take 2 = ["מר'", "יוחנן"]) else
  if p = «lukos-gittin» then decide ((context11bp1.drop 15).take 1 = ["לוקוס"]) else
  if p = «los-gittin» then decide ((context11bp1.drop 16).take 1 = ["ולוס"]) else
  false

theorem textualCase (s : Signature) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «lukos-gittin» = true ∧
     inPassage «los-gittin» = true ∧
     (words.drop 0).take 6 = ["בעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן"]) ∧
    (((context11bp1.drop 0).take 9 = ["עדים", "החתומין", "על", "הגט", "ושמותן", "כשמות", "עובדי", "כוכבים", "מהו"] ∧ (context11bp1.drop 17).take 1 = ["והכשרנו"]) ∧ ((reported s = false ↔ s = .shared) ∧ reported .lukos = reported .los)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (here : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["בעא", "מיניה", "ריש", "לקיש"]) ∧
    (((context11bp1.drop 0).take 9 = ["עדים", "החתומין", "על", "הגט", "ושמותן", "כשמות", "עובדי", "כוכבים", "מהו"] ∧ (context11bp2.drop 8).take 8 = ["אבל", "שמהתא", "אחריני", "דשכיחי", "ישראל", "דמסקי", "בשמהתייהו", "לא"]) ∧ (inferred here true ≠ inferred here false ↔ here = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases here <;> decide

end Talmud.LukosAndLosAsSignatures
