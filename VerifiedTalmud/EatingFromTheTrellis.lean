import VerifiedTalmud.Catalog
/-! 91b:13. The first flag marks produce of the kind he works on, the second the very vine or tree he works on. The mishna forbids eating grapes while working with figs; the model takes the strict view of the dilemma, that he eats only from what he works on. The first flag marks the same kind, the second the same vine. Rav Sheisha son of Rav Idi places the case on a trellis, a single vine spread out, so working on one part and eating from another stays on the same vine. -/
namespace Talmud.EatingFromTheTrellis
open Catalog

def words : List String := ["תא", "שמע", "היה", "עושה", "בתאנים", "לא", "יאכל", "בענבים", "הא", "תאנים", "ותאנים", "דומיא", "דתאנים", "וענבים", "אוכל", "ואי", "אמרת", "עושה", "בגפן", "זה", "אינו", "אוכל", "בגפן", "אחר", "היכי", "משכחת", "לה", "אמר", "רב", "שישא", "בריה", "דרב", "אידי", "במודלית"]

abbrev eats (sameKind sameVine : Bool) : Bool := sameKind && sameVine

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 27).take 6 = ["אמר", "רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 2).take 6 = ["היה", "עושה", "בתאנים", "לא", "יאכל", "בענבים"]) ∧
    (eats false v = false ∧ eats true true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 27).take 7 = ["אמר", "רב", "שישא", "בריה", "דרב", "אידי", "במודלית"]) ∧
    (eats true true = true ∧ eats k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.EatingFromTheTrellis
