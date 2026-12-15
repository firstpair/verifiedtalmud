import VerifiedTalmud.Catalog
/-! 22b:1. The flags mark that she retracted her first statement and that she gave a pretext for it. With a pretext she is believed. The flags mark having learned the ruling and the case being his own. Shmuel learned it forty times, yet would not act on it in a case concerning himself. -/
namespace Talmud.ShmuelLearnedThePretextFortyTimes
open Catalog

def words : List String := ["אמתלא", "לדבריה", "נאמנת", "תנא", "מיניה", "ארבעים", "זימנין", "ואפ\"ה", "לא", "עבד", "שמואל", "עובדא", "בנפשיה"]

abbrev believed (retracted pretext : Bool) := !retracted || pretext
abbrev actsOnIt (learnedRuling ownCase : Bool) := learnedRuling && !ownCase

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שמואל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["אמתלא", "לדבריה", "נאמנת"]) ∧
    (believed true true = true ∧ believed true false = false ∧ believed false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 6 = ["ואפ\"ה", "לא", "עבד", "שמואל", "עובדא", "בנפשיה"]) ∧
    (actsOnIt true true = false ∧ actsOnIt true false = true ∧ actsOnIt false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ShmuelLearnedThePretextFortyTimes
