import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:1. First flag: Shimshai erased the record; second: Gabriel wrote it again. It survives the erasure only because Gabriel rewrote it. First flag: the writing is above (in Heaven); second: it is in Israel’s favor. If writing below in Israel’s favor is not erased, writing above all the more so. -/
namespace Talmud.ShimshaiErasesGabrielWrites
open Catalog

def words : List String := ["ששמשי", "מוחק", "וגבריאל", "כותב", "אמר", "רבי", "אסי", "דרש", "ר'", "שילא", "איש", "כפר", "תמרתא", "ומה", "כתב", "שלמטה", "שלזכותן", "של", "ישראל", "אינו", "נמחק", "כתב", "שלמעלה", "לא", "כל", "שכן"]

abbrev restored (shimshaiErases gabrielWrites : Bool) : Bool := !shimshaiErases || gabrielWrites
abbrev erasable (above favorsIsrael : Bool) : Bool := !favorsIsrael && !above

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 5).take 2 = ["רבי", "אסי"]) else
  if p = «rebbi-shiloh-from-kefar-tamarta» then decide ((words.drop 9).take 1 = ["שילא"]) else
  if p = «gabriel» then decide ((words.drop 2).take 1 = ["וגבריאל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rebbi-shiloh-from-kefar-tamarta» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 0).take 4 = ["ששמשי", "מוחק", "וגבריאל", "כותב"]) ∧
    (restored true true = true ∧ restored true false = false ∧ restored false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rebbi-shiloh-from-kefar-tamarta» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 21).take 5 = ["כתב", "שלמעלה", "לא", "כל", "שכן"]) ∧
    (erasable false true = false ∧ erasable true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ShimshaiErasesGabrielWrites
