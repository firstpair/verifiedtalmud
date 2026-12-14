import VerifiedTalmud.Catalog
/-! 80b:14–17. The leniency for impurity of the deep applies only to impurity from a corpse, excluding for example a creeping animal. The flag says the unknown impurity came from a corpse. Not the nazirite or the one bringing a Pesaḥ, so the priest: impurity of the deep from a corpse is permitted to a priest. The flags are a corpse source and that the statement concerns the priest. -/
namespace Talmud.ImpurityOfTheDeepForAPriest
open Catalog

def paragraph14 : List String := ["אמר", "רבא", "ת\"ש", "דתני", "רבי", "חייא", "לא", "אמרו", "טומאת", "התהום", "אלא", "למת", "בלבד", "מת", "למעוטי", "מאי", "לאו", "למעוטי", "טומאת", "התהום", "דשרץ"]
def paragraph15 : List String := ["ובמאי", "עסקינן", "אי", "נימא", "בבעלים", "ובמאן", "אי", "בנזיר", "מי", "מהני", "ביה", "(במדבר", "ו,", "ט)", "כי", "ימות", "מת", "עליו", "אמר", "רחמנא"]
def paragraph16 : List String := ["אלא", "בעושה", "פסח", "הניחא", "למאן", "דאמר", "אין", "שוחטין", "וזורקין", "על", "טמאי", "שרץ", "אלא", "למאן", "דאמר", "שוחטין", "וזורקין", "על", "טמאי", "שרץ", "השתא", "טומאה", "ידועה", "הותרה", "לו", "טומאת", "התהום", "לא", "כל", "שכן"]
def paragraph17 : List String := ["אלא", "לאו", "בכהן", "ושמע", "מינה", "הותרה", "לו", "טומאת", "התהום"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev deepPermitted (fromCorpse : Bool) : Bool := fromCorpse
abbrev priestPermitted (corpseDeep aboutPriest : Bool) : Bool := corpseDeep && aboutPriest

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 3 = ["דתני", "רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 6).take 7 = ["לא", "אמרו", "טומאת", "התהום", "אלא", "למת", "בלבד"]) ∧
    (deepPermitted true = true ∧ deepPermitted false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 64).take 4 = ["הותרה", "לו", "טומאת", "התהום"]) ∧
    (priestPermitted true true = true ∧ priestPermitted false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityOfTheDeepForAPriest
