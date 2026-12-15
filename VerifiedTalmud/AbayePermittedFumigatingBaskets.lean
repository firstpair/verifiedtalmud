import VerifiedTalmud.Catalog
/-! 27b:5–6. The first flag says he prayed the Shabbat evening prayer early, the second that he did so by mistake (a cloudy day). Abaye permitted the labor because the prayer was a mistake. Rav Dimi bar Livai has no catalog entry and is left unnamed. One who deliberately accepted Shabbat early by praying may not do labor; a mistaken prayer does not bind. -/
namespace Talmud.AbayePermittedFumigatingBaskets
open Catalog

def paragraph5 : List String := ["איני", "והא", "אביי", "שרא", "ליה", "לרב", "דימי", "בר", "ליואי", "לכברויי", "סלי"]
def paragraph6 : List String := ["ההוא", "טעותא", "הואי"]

def words : List String := paragraph5 ++ paragraph6
abbrev laborPermitted (prayedShabbatEarly mistaken : Bool) : Bool := !prayedShabbatEarly || mistaken

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 9 = ["אביי", "שרא", "ליה", "לרב", "דימי", "בר", "ליואי", "לכברויי", "סלי"]) ∧
    (laborPermitted true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 3 = ["ההוא", "טעותא", "הואי"]) ∧
    (laborPermitted a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AbayePermittedFumigatingBaskets
