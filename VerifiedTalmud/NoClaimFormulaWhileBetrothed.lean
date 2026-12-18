import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77a:16–18. The baraita says a partner who declares he has no claim to a field has said nothing. Rabbi Elazar is taken as Rabbi Elazar ben Pedat. He writes it while she is only betrothed, before he has rights in her property. The supporting analogy is Rav Kahana’s waiver of a prospective inheritance. The name is unnumbered because this passage does not distinguish his namesakes. -/
namespace Talmud.NoClaimFormulaWhileBetrothed
open Catalog

def paragraph16 : List String := ["א\"ר", "אלעזר", "בכותב", "לה", "דין", "ודברים", "אין", "לי", "בנכסיך"]
def paragraph17 : List String := ["וכי", "כתב", "לה", "הכי", "מאי", "הוי", "והתניא", "האומר", "לחבירו", "דין", "ודברים", "אין", "לי", "על", "שדה", "זו", "ואין", "לי", "עסק", "בה", "וידי", "מסולקת", "הימנה", "לא", "אמר", "כלום"]
def paragraph18 : List String := ["אמרי", "דבי", "ר'", "ינאי", "בכותב", "לה", "ועודה", "ארוסה", "וכדרב", "כהנא", "דאמר", "רב", "כהנא", "נחלה", "הבאה", "לו", "לאדם", "ממקום", "אחר", "אדם", "מתנה", "עליה", "שלא", "ירשנה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev waiverEffective (alreadyOwns written : Bool) := written && !alreadyOwns

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["אלעזר", "בכותב"]) else
  if p = «the-house-of-rebbi-yanna» then decide ((words.drop 38).take 2 = ["ינאי", "בכותב"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph18.drop 11).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «the-house-of-rebbi-yanna» = true ∧
     (words.drop 18).take 7 = ["דין", "ודברים", "אין", "לי", "על", "שדה", "זו"] ∧
     (words.drop 32).take 3 = ["לא", "אמר", "כלום"]) ∧
    (waiverEffective true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «the-house-of-rebbi-yanna» = true ∧
     (words.drop 39).take 4 = ["בכותב", "לה", "ועודה", "ארוסה"]) ∧
    (waiverEffective false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NoClaimFormulaWhileBetrothed
