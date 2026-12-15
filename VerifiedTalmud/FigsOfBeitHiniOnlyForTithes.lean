import VerifiedTalmud.Catalog
/-! 53a:5. The first flag asks about tithes, the second about the Sabbatical Year. Rabbi Yehuda says only tithes. The first flag says the fruit is unripe, the second that it is the Beit Hini figs (or Tovyana dates), which are eaten unripe. They are obligated in tithes. -/
namespace Talmud.FigsOfBeitHiniOnlyForTithes
open Catalog

def words : List String := ["אמר", "רבי", "יהודה", "לא", "הוזכרו", "פגי", "בית", "היני", "אלא", "לענין", "מעשר", "(דתנן)", "פגי", "בית", "היני", "ואהיני", "דטובינא", "חייבין", "במעשר:"]

abbrev mentionedFor (tithes sabbatical : Bool) : Bool := tithes && !sabbatical
abbrev obligatedInTithes (unripe beitHini : Bool) : Bool := !unripe || beitHini

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 8 = ["לא", "הוזכרו", "פגי", "בית", "היני", "אלא", "לענין", "מעשר"]) ∧
    (mentionedFor a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 7 = ["פגי", "בית", "היני", "ואהיני", "דטובינא", "חייבין", "במעשר:"]) ∧
    (obligatedInTithes true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FigsOfBeitHiniOnlyForTithes
