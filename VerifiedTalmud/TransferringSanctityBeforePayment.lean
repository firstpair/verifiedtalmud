import VerifiedTalmud.Catalog
/-! 14a:12–13. Shmuel at 14a:11 places consecration after construction. Model the transfer as requiring a completed structure and an effective declaration. Assume the wages come from this donation and no other redemption has occurred. -/
namespace Talmud.TransferringSanctityBeforePayment
open Catalog

def paragraph12 : List String := ["מאי", "טעמא", "מאן", "דמתנדב", "מעות", "מקדש", "להו", "דאמר", "תיחול", "קדושת", "מעות", "אבנין"]
def paragraph13 : List String := ["ויהיב", "להון", "לאומנין", "בשכרן"]

def words : List String := paragraph12 ++ paragraph13
def context14ap11 : List String := ["גמ׳", "אמר", "שמואל", "בונין", "בחול", "ואח\"כ", "מקדישין"]
abbrev transferred2066 (finished declared : Bool) := finished && declared
abbrev premature2066 (finished declared paid : Bool) := paid && !transferred2066 finished declared
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context14ap11.drop 2).take 1 = ["שמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["מאן", "דמתנדב", "מעות", "מקדש", "להו"] ∧
     (words.drop 8).take 4 = ["תיחול", "קדושת", "מעות", "אבנין"]) ∧
    (transferred2066 f true = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["תיחול", "קדושת", "מעות", "אבנין"] ∧
     (words.drop 12).take 4 = ["ויהיב", "להון", "לאומנין", "בשכרן"]) ∧
    (premature2066 f d true = false ↔ f = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.TransferringSanctityBeforePayment
