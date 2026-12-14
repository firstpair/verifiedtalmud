import VerifiedTalmud.Catalog
/-! 82b:12–13. The flags record which seeds are sown in one motion; the number counts kinds. Wheat with grape seed and barley with grape seed are each two kinds and each a form of diverse kinds. The same definitions. Rabbi Yoshiya requires wheat, barley and grape seed in one motion, all three kinds; the baraita excludes his view by holding grain with grape seed enough. The catalog entry for Rabbi Yoshiah is dated to the Talmudic era though this speaker is the tanna. -/
namespace Talmud.TwoKindsOfDiverseSowing
open Catalog

def paragraph12 : List String := ["אלא", "לאו", "סומכוס", "היא", "לא", "לעולם", "רבנן", "ומילתא", "אגב", "אורחיה", "קמ\"ל", "דאיכא", "תרי", "גווני", "כלאים"]
def paragraph13 : List String := ["ולאפוקי", "מדרבי", "יאשיה", "דאמר", "רבי", "יאשיה", "עד", "שיזרע", "חטה", "ושעורה", "וחרצן", "במפולת", "יד", "קמ\"ל", "דכי", "זרע", "חטה", "וחרצן", "ושעורה", "וחרצן", "נמי", "מחייב"]

def words : List String := paragraph12 ++ paragraph13
abbrev seedKinds (wheat barley grape : Bool) : Nat := (if wheat then 1 else 0) + (if barley then 1 else 0) + (if grape then 1 else 0)
abbrev yoshiyaLiable (wheat barley grape : Bool) : Bool := seedKinds wheat barley grape == 3
abbrev baraitaLiable (wheat barley grape : Bool) : Bool := grape && (wheat || barley)

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 2).take 1 = ["סומכוס"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 19).take 2 = ["רבי", "יאשיה"]) else
  false

theorem textualCase  :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 11).take 4 = ["דאיכא", "תרי", "גווני", "כלאים"]) ∧
    (seedKinds true false true = 2 ∧ seedKinds false true true = 2 ∧ baraitaLiable true false true = true ∧ baraitaLiable false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 21).take 7 = ["עד", "שיזרע", "חטה", "ושעורה", "וחרצן", "במפולת", "יד"]) ∧
    (yoshiyaLiable true true true = true ∧ yoshiyaLiable true false true = false ∧ baraitaLiable true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoKindsOfDiverseSowing
