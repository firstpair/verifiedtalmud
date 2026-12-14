import VerifiedTalmud.Catalog
/-! 42a:5–6. The first flag marks the red heifer rather than the High Priest’s bull, the second the view the Gemara assigns to Rav. Rabbi Zeira reports the ruling with Rav’s comment that “Eleazar” and “statute” are written of the heifer, so Rav is the one who invalidates it. -/
namespace Talmud.HeiferAndBullByANonPriest
open Catalog

def paragraph5 : List String := ["איתמר", "שחיטת", "פרה", "ופרו", "רב", "ושמואל", "חד", "אמר", "פרה", "פסולה", "פרו", "כשרה", "וחד", "אמר", "פרו", "פסולה", "פרה", "כשרה"]
def paragraph6 : List String := ["תסתיים", "דרב", "הוא", "דאמר", "פרה", "פסולה", "דאמר", "ר'", "זירא", "שחיטת", "פרה", "בזר", "פסולה", "ואמר", "רב", "עלה", "אלעזר", "וחוקה", "שנינו", "בה"]

def words : List String := paragraph5 ++ paragraph6
abbrev validByNonPriest (isHeifer ravView : Bool) := if ravView then !isHeifer else isHeifer

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["ושמואל"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 6).take 12 = ["חד", "אמר", "פרה", "פסולה", "פרו", "כשרה", "וחד", "אמר", "פרו", "פסולה", "פרה", "כשרה"]) ∧
    (validByNonPriest true true = false ∧ validByNonPriest false true = true ∧ validByNonPriest true false = true ∧ validByNonPriest false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 27).take 11 = ["שחיטת", "פרה", "בזר", "פסולה", "ואמר", "רב", "עלה", "אלעזר", "וחוקה", "שנינו", "בה"]) ∧
    (validByNonPriest true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeiferAndBullByANonPriest
