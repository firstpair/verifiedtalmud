import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 63a:1–2. The flags mark a living teacher and a place far from him. Ḥarta De’argez was far from Rav Ḥisda, so ruling there was allowed. Ravina examined a knife in Babylonia while Rav Ashi, his teacher, lived there too; near a living teacher one may not rule. -/
namespace Talmud.RulingInTheTeachersLifetime
open Catalog

def paragraph1 : List String := ["רב", "המנונא", "אורי", "בחרתא", "דארגז", "בשני", "דרב", "חסדא"]
def paragraph2 : List String := ["רבינא", "סר", "סכינא", "בבבל", "א\"ל", "רב", "אשי", "מאי", "טעמא", "עבד", "מר", "הכי"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayRule (teacherAlive farAway : Bool) : Bool := !teacherAlive || farAway

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["דרב", "חסדא"]) else
  if p = «ravina-(i)» then decide ((words.drop 8).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 2 = ["רב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((paragraph1.drop 0).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase (t : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 6 = ["אורי", "בחרתא", "דארגז", "בשני", "דרב", "חסדא"]) ∧
    (mayRule t true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 5 = ["מאי", "טעמא", "עבד", "מר", "הכי"]) ∧
    (mayRule true f = f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RulingInTheTeachersLifetime
