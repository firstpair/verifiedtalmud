import VerifiedTalmud.Catalog
/-! 86a:4–5. The flag marks a judge who imposes liability for indirect damage. With a debt of 100 and paper worth 1, he collects 100; one who does not collects only the paper. He collected the full value, as for a beam fit for a sculpture, which is the indirect-damage ruling for any amounts. Rafram is taken as the later Rafram, Rav Ashi’s contemporary. -/
namespace Talmud.IndirectDamageFullValue
open Catalog

def paragraph4 : List String := ["אמר", "אמימר", "מאן", "דדאין", "דינא", "דגרמי", "מגבי", "ביה", "דמי", "שטרא", "מעליא", "מאן", "דלא", "דאין", "דינא", "דגרמי", "מגבי", "ביה", "דמי", "ניירא", "בעלמא"]
def paragraph5 : List String := ["הוה", "עובדא", "וכפייה", "רפרם", "לרב", "אשי", "ואגבי", "ביה", "כי", "כשורא", "לצלמי:"]

def words : List String := paragraph4 ++ paragraph5
abbrev collected (judgesIndirect : Bool) (debt paper : Nat) : Nat := if judgesIndirect then debt else paper

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 2 = ["אמר", "אמימר"]) else
  if p = «rafram-(ii)» then decide ((words.drop 23).take 2 = ["וכפייה", "רפרם"]) else
  if p = «rav-ashi» then decide ((words.drop 25).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     inPassage «rafram-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 9 = ["מאן", "דדאין", "דינא", "דגרמי", "מגבי", "ביה", "דמי", "שטרא", "מעליא"]) ∧
    (collected true 100 1 = 100 ∧ collected false 100 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (debt paper : Nat) :
    (inPassage «amemar» = true ∧
     inPassage «rafram-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 27).take 5 = ["ואגבי", "ביה", "כי", "כשורא", "לצלמי:"]) ∧
    (collected true debt paper = debt) := by
  refine ⟨by decide, ?_⟩
  simp [collected]

end Talmud.IndirectDamageFullValue
