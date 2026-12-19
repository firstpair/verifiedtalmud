import VerifiedTalmud.Catalog
/-! 9a:6–9. Two. Husband. -/
namespace Talmud.ChallengeByHusband
open Catalog

def paragraph6 : List String := ["אם", "יש", "עליו", "עוררין", "יתקיים", "בחותמיו:", "ערער", "כמה", "אילימא", "ערער", "חד", "והאמר", "ר'", "יוחנן", "דברי", "הכל", "אין", "ערער", "פחות", "משנים"]
def paragraph7 : List String := ["ואלא", "ערער", "תרי", "תרי", "ותרי", "נינהו", "מאי", "חזית", "דסמכת", "אהני", "סמוך", "אהני", "אלא", "ערער", "דבעל:"]
def paragraph8 : List String := ["מתני׳", "המביא", "גט", "ממדינת", "הים", "ואינו", "יכול", "לומר", "בפ\"נ", "ובפ\"נ", "אם", "יש", "עליו", "עדים", "יתקיים", "בחותמיו"]
def paragraph9 : List String := ["אחד", "גיטי", "נשים", "ואחד", "שחרורי", "עבדים", "שוו", "למוליך", "ולמביא", "וזו", "אחת", "מן", "הדרכים", "ששוו", "גיטי", "נשים", "לשחרורי", "עבדים:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev husband5026 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 4 = ["אין", "ערער", "פחות", "משנים"]) ∧
    (husband5026 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 3 = ["אלא", "ערער", "דבעל:"]) ∧
    (husband5026 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChallengeByHusband
