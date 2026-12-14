import VerifiedTalmud.Catalog
/-! 6a:9–10. A true flag marks the reddish mixed shade, a false one the plain white. Give each shade a brightness. The lime shade is duller than the snow-bright one. -/
namespace Talmud.AkivaOnMixedShades
open Catalog

def paragraph9 : List String := ["אימור", "דשמעת", "ליה", "לרבי", "עקיבא", "בפתוך", "בחלוק", "מי", "שמעת", "ליה"]
def paragraph10 : List String := ["וכי", "תימא", "כי", "היכי", "דשמעת", "ליה", "בפתוך", "הכי", "שמעת", "ליה", "בחלוק", "ובפתוך", "גופיה", "מי", "שמעת", "ליה", "והתניא", "רבי", "עקיבא", "אומר", "אדמדם", "שבזה", "ושבזה", "כיין", "המזוג", "במים", "אלא", "של", "בהרת", "עזה", "כשלג", "ושל", "סיד", "דיהה", "הימנה"]

def words : List String := paragraph9 ++ paragraph10
abbrev heard (mixed : Bool) := mixed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 2 = ["לרבי", "עקיבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 10 = ["אימור", "דשמעת", "ליה", "לרבי", "עקיבא", "בפתוך", "בחלוק", "מי", "שמעת", "ליה"]) ∧
    (heard m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (lime snow : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 8 = ["של", "בהרת", "עזה", "כשלג", "ושל", "סיד", "דיהה", "הימנה"]) ∧
    (lime < snow → lime ≠ snow ∧ lime + 1 ≤ snow) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AkivaOnMixedShades
