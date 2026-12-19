import VerifiedTalmud.Catalog
/-! 23a:1–2. Death and life. The flag says whether adult; minors are acquired. -/
namespace Talmud.ConvertSlavesAbbaShaul
open Catalog

def paragraph1 : List String := ["זה", "פירש", "למיתה", "וזה", "פירש", "לחיים"]
def paragraph2 : List String := ["ואיכא", "דאמרי", "קטן", "הוה", "ודלא", "כאבא", "שאול", "דתניא", "גר", "שמת", "ובזבזו", "ישראל", "נכסיו", "והיו", "בהן", "עבדים", "בין", "גדולים", "בין", "קטנים", "קנו", "עצמן", "בני", "חורין", "אבא", "שאול", "אומר", "גדולים", "קנו", "עצמן", "בני", "חורין", "קטנים", "כל", "המחזיק", "בהן", "זכה", "בהן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev freed5555 (adult : Bool) : Bool := adult

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 30).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 0).take 6 = ["זה", "פירש", "למיתה", "וזה", "פירש", "לחיים"]) ∧
    (freed5555 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 38).take 6 = ["קטנים", "כל", "המחזיק", "בהן", "זכה", "בהן:"]) ∧
    (freed5555 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertSlavesAbbaShaul
