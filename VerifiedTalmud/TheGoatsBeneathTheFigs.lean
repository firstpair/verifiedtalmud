import VerifiedTalmud.Catalog
/-! 111b:22. At Benei Berak the fig trees supply the honey and the goats the milk. The narrative names honey first. Its closing interpretation names milk first and retains both liquids. -/
namespace Talmud.TheGoatsBeneathTheFigs
open Catalog

def words : List String := ["רמי", "בר", "יחזקאל", "איקלע", "לבני", "ברק", "חזנהו", "להנהו", "עיזי", "דקאכלן", "תותי", "תאיני", "וקנטיף", "דובשא", "מתאיני", "וחלבא", "טייף", "מנייהו", "ומיערב", "בהדי", "הדדי", "אמר", "היינו", "זבת", "חלב", "ודבש"]

inductive Source where | figs | goats deriving DecidableEq
inductive Liquid where | honey | milk deriving DecidableEq
abbrev yields : Source → Liquid | .figs => .honey | .goats => .milk

def inPassage (p : Person) : Bool :=
  if p = «rami-b-yechezkel» then decide ((words.drop 0).take 3 = ["רמי", "בר", "יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-yechezkel» = true ∧
     (words.drop 12).take 6 = ["וקנטיף", "דובשא", "מתאיני", "וחלבא", "טייף", "מנייהו"]) ∧
    (yields .figs = .honey ∧ yields .goats = .milk) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-yechezkel» = true ∧
     (words.drop 18).take 8 = ["ומיערב", "בהדי", "הדדי", "אמר", "היינו", "זבת", "חלב", "ודבש"]) ∧
    ([yields .figs,yields .goats].reverse = [.milk,.honey]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGoatsBeneathTheFigs
