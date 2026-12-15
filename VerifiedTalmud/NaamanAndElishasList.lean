import VerifiedTalmud.Catalog
/-! 47a:7. Compare Naaman’s offer of talents with the opening category of the rebuke. This list makes no claim that all the items were received. Keep the two kinds of livestock and the two servant terms separate as in the Hebrew enumeration. -/
namespace Talmud.NaamanAndElishasList
open Catalog

def words : List String := ["אלישע", "מאי", "היא", "דכתיב", "(מלכים", "ב", "ה,", "כג)", "ויאמר", "נעמן", "הואל", "קח", "ככרים", "וכתיב", "ויאמר", "אליו", "לא", "לבי", "הלך", "כאשר", "הפך", "איש", "מעל", "מרכבתו", "לקראתך", "העת", "לקחת", "את", "הכסף", "ולקחת", "בגדים", "וזיתים", "וכרמים", "וצאן", "ובקר", "ועבדים", "ושפחות"]

inductive Kind where | silver | clothing | olives | vines | sheep | cattle | menservants | maidservants deriving DecidableEq
abbrev inventory := [Kind.silver,.clothing,.olives,.vines,.sheep,.cattle,.menservants,.maidservants]

def inPassage (p : Person) : Bool :=
  if p = «elisha» then decide ((words.drop 0).take 1 = ["אלישע"]) else
  if p = «naaman» then decide ((words.drop 9).take 1 = ["נעמן"]) else
  false

theorem textualCase  :
    (inPassage «elisha» = true ∧
     inPassage «naaman» = true ∧
     (words.drop 8).take 5 = ["ויאמר", "נעמן", "הואל", "קח", "ככרים"] ∧
     (words.drop 25).take 4 = ["העת", "לקחת", "את", "הכסף"]) ∧
    (inventory.head? = some .silver) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «elisha» = true ∧
     inPassage «naaman» = true ∧
     (words.drop 29).take 8 = ["ולקחת", "בגדים", "וזיתים", "וכרמים", "וצאן", "ובקר", "ועבדים", "ושפחות"]) ∧
    (inventory.tail.length = 7 ∧ inventory.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaamanAndElishasList
