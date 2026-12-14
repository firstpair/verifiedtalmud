import VerifiedTalmud.Catalog
/-! 5b:8. One who moved objects from corner to corner, then changed his mind and carried them out, is exempt; the first flag marks a lifting done for carrying out. The lifting was not done for this purpose from the outset, so liability needs both an intended lifting and carrying out; the paragraph adds that two Amoraim transmitted the rule in different words. -/
namespace Talmud.CornerToCornerChangeOfMind
open Catalog

def words : List String := ["מאי", "קמ\"ל", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך", "הא", "אמרה", "רבי", "יוחנן", "חדא", "זימנא", "דאמר", "רב", "ספרא", "א\"ר", "אמי", "א\"ר", "יוחנן", "המעביר", "חפצים", "מזוית", "לזוית", "ונמלך", "עליהן", "והוציאן", "פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך", "אמוראי", "נינהו", "מר", "אמר", "לה", "בהאי", "לישנא", "ומר", "אמר", "לה", "בהאי", "לישנא:"]

abbrev liable (liftedForIt carriedOut : Bool) : Bool := liftedForIt && carriedOut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["רבי", "יוחנן", "חדא"]) else
  if p = «rav-safra» then decide ((words.drop 15).take 2 = ["רב", "ספרא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 18).take 1 = ["אמי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 21).take 8 = ["המעביר", "חפצים", "מזוית", "לזוית", "ונמלך", "עליהן", "והוציאן", "פטור"]) ∧
    (liable false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 2).take 6 = ["שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]) ∧
    (liable l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.CornerToCornerChangeOfMind
