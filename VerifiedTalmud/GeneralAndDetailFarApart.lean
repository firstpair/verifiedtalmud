import VerifiedTalmud.Catalog
/-! 85a:1–2. They disagree only about a generalization and a detail that stand apart in the verse. The first flag says the view of ben Azzai is followed, the second that the terms are far apart; when they are adjacent the rule is applied on either view. Rabbi does not apply generalization and detail across the intervening words, so a burn without a bruise also incurs payment for pain; ben Azzai applies it. -/
namespace Talmud.GeneralAndDetailFarApart
open Catalog

def paragraph1 : List String := ["בכלל", "ופרט", "המרוחקים", "זה", "מזה", "קמפלגי"]
def paragraph2 : List String := ["רבי", "סבר", "אין", "דנין", "אותו", "בכלל", "ופרט", "ובן", "עזאי", "סבר", "דנין", "אותו", "בכלל", "ופרט", "וכי", "תימא", "חבורה", "לרבי", "למה", "לי", "לדמים", "יתרים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev expounds (benAzzaiView farApart : Bool) : Bool := !farApart || benAzzaiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 3 = ["רבי", "סבר", "אין"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 13).take 3 = ["ובן", "עזאי", "סבר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 6 = ["בכלל", "ופרט", "המרוחקים", "זה", "מזה", "קמפלגי"]) ∧
    (expounds b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 6).take 11 = ["רבי", "סבר", "אין", "דנין", "אותו", "בכלל", "ופרט", "ובן", "עזאי", "סבר", "דנין"]) ∧
    (expounds false true = false ∧ expounds true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GeneralAndDetailFarApart
