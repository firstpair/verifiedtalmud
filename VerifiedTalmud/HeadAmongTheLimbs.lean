import VerifiedTalmud.Catalog
/-! 29a:2–3. The flags mark the head having emerged, most limbs having emerged, and Rabbi Yoḥanan’s view. Rabbi Elazar is taken as the amora ben Pedat, beside Rabbi Yoḥanan. For him the head exempts as birth even before most limbs emerge. -/
namespace Talmud.HeadAmongTheLimbs
open Catalog

def paragraph2 : List String := ["יצא", "מחותך", "או", "מסורס", "וכו'", "א\"ר", "אלעזר", "אפילו", "הראש", "עמהן"]
def paragraph3 : List String := ["ור'", "יוחנן", "אמר", "לא", "שנו", "אלא", "שאין", "הראש", "עמהן", "אבל", "הראש", "עמהן", "הראש", "פוטר"]

def words : List String := paragraph2 ++ paragraph3
abbrev bornBy (headOut mostLimbs yohanan : Bool) : Bool := mostLimbs || (yohanan && headOut)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 3 = ["אפילו", "הראש", "עמהן"]) ∧
    (bornBy true false false = false ∧ bornBy false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 11 = ["לא", "שנו", "אלא", "שאין", "הראש", "עמהן", "אבל", "הראש", "עמהן", "הראש", "פוטר"]) ∧
    (bornBy true false true = true ∧ bornBy false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeadAmongTheLimbs
