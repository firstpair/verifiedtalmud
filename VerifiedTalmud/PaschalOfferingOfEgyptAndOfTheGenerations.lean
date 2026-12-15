import VerifiedTalmud.Catalog
/-! 82a:12–14. The first flag marks that both offerings could have come from second-tithe money, the second that their rites are alike. In Egypt there was no second tithe, so the possible cannot be derived from the impossible. Rabbi Eliezer is the Tanna Rabbi Eliezer ben Hyrcanus. The Paschal offering in Egypt required no placing of blood and sacrificial portions on the altar, so the rites differ (second flag false) and no derivation follows. -/
namespace Talmud.PaschalOfferingOfEgyptAndOfTheGenerations
open Catalog

def paragraph12 : List String := ["גמ׳", "ופסח", "גופיה", "מנא", "לן", "דתניא", "ר'", "אליעזר", "אומר", "נאמר", "פסח", "במצרים", "ונאמר", "פסח", "לדורות", "מה", "פסח", "האמור", "במצרים", "לא", "בא", "אלא", "מן", "החולין", "אף", "פסח", "האמור", "לדורות", "לא", "בא", "אלא", "מן", "החולין"]
def paragraph13 : List String := ["אמר", "לו", "רבי", "עקיבא", "וכי", "דנין", "אפשר", "משאי", "אפשר", "אמר", "לו", "אף", "על", "פי", "שאי", "אפשר", "ראייה", "גדולה", "היא", "ונלמד", "הימנה"]
def paragraph14 : List String := ["חזר", "רבי", "עקיבא", "ודנו", "דין", "אחר", "מה", "לפסח", "מצרים", "שכן", "אין", "טעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev akivaAllows (possibleInBoth sameRites : Bool) : Bool := possibleInBoth && sameRites

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["ר'", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 35).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 5 = ["וכי", "דנין", "אפשר", "משאי", "אפשר"]) ∧
    (akivaAllows false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 63).take 6 = ["שכן", "אין", "טעון", "מתן", "דמים", "ואימורין"]) ∧
    (akivaAllows p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PaschalOfferingOfEgyptAndOfTheGenerations
