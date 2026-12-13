import VerifiedTalmud.Catalog
/-! 55b:2. Rabbi Shimon ben Elazar argues that had they believed, their time would not yet have come. Under that supposition the conditional rules out death being due then. Within the stated conditional, a time already due excludes the supposition of belief. This implication concerns the two figures in the passage. -/
namespace Talmud.MosesAaronCounterfactual
open Catalog

def words : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "ר\"ש", "בן", "אלעזר", "אומר", "אף", "משה", "ואהרן", "בחטאם", "מתו", "שנא'", "(במדבר", "כ,", "יב)", "יען", "לא", "האמנתם", "בי", "הא", "האמנתם", "בי", "עדיין", "לא", "הגיע", "זמנכם", "ליפטר", "מן", "העולם"]

abbrev claim (believed dueNow : Bool) := believed = true → dueNow = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 6).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  if p = «moses» then decide ((words.drop 11).take 1 = ["משה"]) else
  if p = «aaron» then decide ((words.drop 12).take 1 = ["ואהרן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 10).take 5 = ["אף", "משה", "ואהרן", "בחטאם", "מתו"] ∧
     (words.drop 23).take 10 = ["הא", "האמנתם", "בי", "עדיין", "לא", "הגיע", "זמנכם", "ליפטר", "מן", "העולם"]) ∧
    (claim true d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 19).take 4 = ["יען", "לא", "האמנתם", "בי"]) ∧
    (claim b true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MosesAaronCounterfactual
