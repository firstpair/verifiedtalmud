import VerifiedTalmud.Catalog
/-! 93a:6. Rabbi Abbahu: one should always be among the pursued and not the pursuers. The flag marks a pursuer. No birds are pursued more than doves and pigeons, and the verse made them fit for the altar. The first flag marks being pursued, the second a bird. -/
namespace Talmud.PursuedRatherThanPursuer
open Catalog

def words : List String := ["אמר", "רבי", "אבהו", "לעולם", "יהא", "אדם", "מן", "הנרדפין", "ולא", "מן", "הרודפין", "שאין", "לך", "נרדף", "בעופות", "יותר", "מתורים", "ובני", "יונה", "והכשירן", "הכתוב", "לגבי", "מזבח:"]

abbrev fitForAltar (pursued bird : Bool) : Bool := pursued && bird
abbrev counsel (p : Person) (pursuer : Bool) : Bool := decide (p = «rabbi-abahu») && !pursuer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 11 = ["אמר", "רבי", "אבהו", "לעולם", "יהא", "אדם", "מן", "הנרדפין", "ולא", "מן", "הרודפין"]) ∧
    (counsel «rabbi-abahu» p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 12 = ["שאין", "לך", "נרדף", "בעופות", "יותר", "מתורים", "ובני", "יונה", "והכשירן", "הכתוב", "לגבי", "מזבח:"]) ∧
    (fitForAltar true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PursuedRatherThanPursuer
