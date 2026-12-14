import VerifiedTalmud.Catalog
/-! 129b:2. Eating, drinking, sleeping, bloodletting and intercourse, each followed by standing: five, as the master’s list says. The flags mark that he let blood and that he waited a little before rising. Rising is safe unless he let blood without waiting. -/
namespace Talmud.RiseSlowlyAfterBloodletting
open Catalog

def words : List String := ["רב", "ושמואל", "דאמרי", "תרוייהו", "האי", "מאן", "דעביד", "מילתא", "לישהי", "פורתא", "והדר", "ליקום", "דאמר", "מר", "ה'", "דברים", "קרובין", "למיתה", "יותר", "מן", "החיים", "ואלו", "הן", "אכל", "ועמד", "שתה", "ועמד", "ישן", "ועמד", "הקיז", "דם", "ועמד", "שימש", "מטתו", "ועמד"]

abbrev nearDeath (ate drank slept bled cohabited : Nat) : Nat := ate + drank + slept + bled + cohabited
abbrev safeRise (letBlood waited : Bool) : Bool := !letBlood || waited

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["ושמואל"]) else
  false

theorem textualCase (a d s b c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 5 = ["קרובין", "למיתה", "יותר", "מן", "החיים"]) ∧
    (a = 1 → d = 1 → s = 1 → b = 1 → c = 1 → nearDeath a d s b c = 5) := by
  refine ⟨by decide, ?_⟩
  unfold nearDeath
  omega

theorem consequence (l w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["לישהי", "פורתא", "והדר", "ליקום"]) ∧
    (safeRise l w = false ↔ l = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

end Talmud.RiseSlowlyAfterBloodletting
