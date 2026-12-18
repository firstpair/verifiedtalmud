import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 67a:6. Model the first view by any circulation and the second by ordinary circulation. The marginal case earns an increase under the first view alone. Within this comparison both rules increase the amount for ordinary currency and neither does so for unusable currency. Only difficult circulation separates them. -/
namespace Talmud.GoldDinariiInDifficultCirculation
open Catalog

def words : List String := ["לא", "לעולם", "אסיפא", "ודנפקי", "ע\"י", "הדחק", "ובהא", "קמיפלגי", "מר", "סבר", "כיון", "דנפקי", "משבחינן", "לה", "ומר", "סבר", "כיון", "דלא", "נפקי", "אלא", "ע\"י", "הדחק", "לא", "משבחינן", "לה"]

inductive Use173 where | ordinary | difficult | none deriving DecidableEq
abbrev increase173 (u : Use173) := (u != .none, u == .ordinary)


def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 5 = ["ומר", "סבר", "כיון", "דלא", "נפקי"]) else
  false

theorem textualCase  :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (((words.drop 3).take 3 = ["ודנפקי", "ע\"י", "הדחק"] ∧
     (words.drop 10).take 4 = ["כיון", "דנפקי", "משבחינן", "לה"]) ∧
    (increase173 .difficult = (true,false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Use173) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (((words.drop 16).take 9 = ["כיון", "דלא", "נפקי", "אלא", "ע\"י", "הדחק", "לא", "משבחינן", "לה"]) ∧
    ((increase173 u).1 ≠ (increase173 u).2 ↔ u = .difficult)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.GoldDinariiInDifficultCirculation
