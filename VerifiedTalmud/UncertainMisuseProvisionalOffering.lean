import VerifiedTalmud.Catalog
/-! 22a:20. The first flag marks Rabbi Akiva’s view (written ר"ע in this clause and spelled out in the next), the second an uncertain misuse. The Rabbis exempt. The first flag marks that the misuse became known, the second that he then brings a certain guilt offering with the payment. -/
namespace Talmud.UncertainMisuseProvisionalOffering
open Catalog

def words : List String := ["מתני׳", "ר\"ע", "מחייב", "על", "ספק", "מעילה", "אשם", "תלוי", "וחכמים", "פוטרים", "ומודה", "ר'", "עקיבא", "שאינו", "מביא", "את", "מעילתו", "עד", "שיתודע", "לו", "שיביא", "עמו", "אשם", "ודאי"]

abbrev bringsProvisional (akivaView uncertain : Bool) := akivaView && uncertain
abbrev repaysMisuse (becameKnown withCertainOffering : Bool) := becameKnown && withCertainOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 3 = ["ומודה", "ר'", "עקיבא"]) else
  false

theorem textualCase (u a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 8 = ["מחייב", "על", "ספק", "מעילה", "אשם", "תלוי", "וחכמים", "פוטרים"]) ∧
    (bringsProvisional true true = true ∧ bringsProvisional false u = false ∧ bringsProvisional a false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 11 = ["שאינו", "מביא", "את", "מעילתו", "עד", "שיתודע", "לו", "שיביא", "עמו", "אשם", "ודאי"]) ∧
    (repaysMisuse false c = false ∧ repaysMisuse true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UncertainMisuseProvisionalOffering
