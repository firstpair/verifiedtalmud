import VerifiedTalmud.Catalog
/-! 56b:5–6. Ḥizkiya reads the verse as: lest it be burned, so benefit is forbidden and the betrothal fails; if he sold them and betrothed with the proceeds, it holds. The flags mark a prior sale and forbidden benefit. Rav Ashi reads: lest it be consecrated. Consecrated property transfers its sanctity to its price, which would forbid the proceeds; the Mishnah allows them, so the conclusion follows Ḥizkiya. -/
namespace Talmud.DiverseKindsLestItBeBurned
open Catalog

def paragraph5 : List String := ["בכלאי", "הכרם", "מנלן", "אמר", "חזקיה", "אמר", "קרא", "(דברים", "כב,", "ט)", "פן", "תקדש", "פן", "תוקד", "אש"]
def paragraph6 : List String := ["רב", "אשי", "אמר", "פן", "יהיה", "קדש", "אי", "מה", "קדש", "תופס", "את", "דמיו", "ויוצא", "לחולין", "אף", "כלאי", "הכרם", "תופס", "את", "דמיו", "ויוצא", "לחולין", "אלא", "מחוורתא", "כדחזקיה"]

def words : List String := paragraph5 ++ paragraph6
abbrev betrothalValid (soldFirst benefitForbidden : Bool) := soldFirst || !benefitForbidden
abbrev proceedsForbidden (ravAshiReading sold : Bool) := ravAshiReading && sold

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 4).take 1 = ["חזקיה"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["פן", "תקדש", "פן", "תוקד", "אש"]) ∧
    (betrothalValid false true = false ∧ betrothalValid true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 8 = ["אי", "מה", "קדש", "תופס", "את", "דמיו", "ויוצא", "לחולין"]) ∧
    (proceedsForbidden true s = s ∧ betrothalValid true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DiverseKindsLestItBeBurned
