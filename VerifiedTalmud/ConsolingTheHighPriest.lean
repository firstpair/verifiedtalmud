import VerifiedTalmud.Catalog
/-! 19a:8–9. The flag says whether the one is the former anointed priest. No; Rav Pappa infers three rulings. -/
namespace Talmud.ConsolingTheHighPriest
open Catalog

def paragraph8 : List String := ["כשהוא", "מנחם:", "ת\"ר", "כשהוא", "עובר", "בשורה", "לנחם", "את", "אחרים", "סגן", "ומשוח", "שעבר", "בימינו", "וראש", "בית", "אב", "ואבלים", "וכל", "העם", "משמאלו", "וכשהוא", "עומד", "בשורה", "ומתנחם", "מאחרים", "סגן", "מימינו", "וראש", "בית", "אב", "וכל", "העם", "משמאלו"]
def paragraph9 : List String := ["אבל", "משוח", "שעבר", "לא", "אתי", "גביה", "מ\"ט", "חלשא", "דעתיה", "סבר", "קא", "חדי", "בי", "א\"ר", "פפא", "ש\"מ", "מהא", "מתניתא", "תלת", "שמע", "מינה", "היינו", "סגן", "היינו", "ממונה", "ושמע", "מינה", "אבלים", "עומדין", "וכל", "העם", "עוברין", "ושמע", "מינה", "אבלים", "לשמאל", "המנחמין", "הן", "עומדין"]

def words : List String := paragraph8 ++ paragraph9
abbrev approaches2331 (formerAnointed : Bool) := !formerAnointed

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 46).take 2 = ["א\"ר", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 4 = ["סגן", "ומשוח", "שעבר", "בימינו"]) ∧
    (approaches2331 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 33).take 6 = ["אבל", "משוח", "שעבר", "לא", "אתי", "גביה"]) ∧
    (approaches2331 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsolingTheHighPriest
