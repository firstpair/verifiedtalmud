import VerifiedTalmud.Catalog
/-! 12a:6–8. Taking slaves does not acquire the movables. The first flag treats slaves like land; the second that he took the slaves. The Sage who offers the second answer, given as Rav Ika son of Rav Idi, is left unnamed: the catalog and English give Rav Ika son of Rav Ami. It rules he does acquire them, for that tanna holds slaves are like land. -/
namespace Talmud.SlavesAcquiredWithMovables
open Catalog

def paragraph6 : List String := ["מכר", "לו", "עבדים", "וקרקעות", "החזיק", "בעבדים", "לא", "קנה", "קרקעות", "בקרקעות", "לא", "קנה", "עבדים", "קרקעות", "ומטלטלין", "החזיק", "בקרקע", "קנה", "מטלטלין", "במטלטלין", "לא", "קנה", "קרקע", "עבדים", "ומטלטלין", "החזיק", "בעבדים", "לא", "קנה", "מטלטלין", "במטלטלין", "לא", "קנה", "עבדים"]
def paragraph7 : List String := ["והתניא", "החזיק", "בעבדים", "קנה", "מטלטלין"]
def paragraph8 : List String := ["מאי", "לאו", "בהא", "קמפלגי", "דמר", "סבר", "עבדים", "כמקרקעי", "דמי", "ומר", "סבר", "עבדים", "כמטלטלין", "דמי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev movablesAcquired (slavesAsLand tookSlaves : Bool) := tookSlaves && slavesAsLand

theorem textualCase (l : Bool) :
    ((words.drop 25).take 5 = ["החזיק", "בעבדים", "לא", "קנה", "מטלטלין"]) ∧
    (movablesAcquired false true = false ∧ movablesAcquired l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 34).take 5 = ["והתניא", "החזיק", "בעבדים", "קנה", "מטלטלין"]) ∧
    (movablesAcquired l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SlavesAcquiredWithMovables
