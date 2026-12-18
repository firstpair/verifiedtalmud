import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 32a:8–9. The clause is quoted before further opinions are added. Two sins are named for the unlearned, and Rabbi Yose counts three in the woman. -/
namespace Talmud.SinsAndDeathCounts
open Catalog

def paragraph8 : List String := ["תנו", "רבנן", "על", "שלש", "עבירות", "נשים", "מתות", "יולדות", "רבי", "אלעזר", "אומר", "נשים", "מתות", "ילדות", "ר'", "אחא", "אומר", "בעון", "שמכבסות", "צואת", "בניהם", "בשבת", "וי\"א", "על", "שקורין", "לארון", "הקודש", "ארנא."]
def paragraph9 : List String := ["תניא", "ר'", "ישמעאל", "בן", "אלעזר", "אומר", "בעון", "שני", "דברים", "עמי", ".", "הארצות", "מתים", "על", "שקורין", "לארון", "הקודש", "ארנא", "ועל", "שקורין", "לבית", "הכנסת", "בית", "עם", "תניא", "ר'", "יוסי", "אומר", "שלשה", "בדקי", "מיתה", "נבראו", "באשה", "ואמרי", "לה", "שלשה", "דבקי", "מיתה", "נדה", "וחלה", "והדלקת", "הנר", "חדא", "כר'", "אלעזר", "וחדא", "כרבנן"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 54).take 2 = ["יוסי", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «elazar-shabbat-32a» then decide ((paragraph8.drop 8).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-aha-shabbat-32a» then decide ((paragraph8.drop 15).take 2 = ["אחא", "אומר"]) else
  if p = «rabbi-yishmael-b-elazar» then decide ((paragraph9.drop 2).take 3 = ["ישמעאל", "בן", "אלעזר"]) else
  false

theorem textualCase (n : Nat) :
    (participant «elazar-shabbat-32a» = true ∧
     participant «rabbi-aha-shabbat-32a» = true ∧
     participant «rabbi-yishmael-b-elazar» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 5 = ["על", "שלש", "עבירות", "נשים", "מתות"]) ∧
    (n = 3 → 2 < n ∧ n < 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s d : Nat) :
    (participant «elazar-shabbat-32a» = true ∧
     participant «rabbi-aha-shabbat-32a» = true ∧
     participant «rabbi-yishmael-b-elazar» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 3 = ["בעון", "שני", "דברים"] ∧
     (words.drop 56).take 5 = ["שלשה", "בדקי", "מיתה", "נבראו", "באשה"]) ∧
    (s = 2 → d = 3 → s < d ∧ s + d = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SinsAndDeathCounts
