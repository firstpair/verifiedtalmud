import VerifiedTalmud.Catalog
/-! 82b:12. In Shmuel’s report in the name of Rabbi Eliezer, a communal peace offering already has the proof from the basins. In that case varying the proposed inference adds no new requirement. Abraham’s knife supplies the source in the next line. For a target with no independent proof about the knife, but one about the basin, the two inferences have different effects exactly when the source carries the requirement. -/
namespace Talmud.VesselsInTheSacrificeComparison
open Catalog

def words : List String := ["עולה", "מה", "עולה", "טעונה", "כלי", "אף", "כל", "טעון", "כלי", "מאי", "היא", "אילימא", "מזרק", "גבי", "זבחי", "שלמי", "ציבור", "נמי", "כתיב", "(שמות", "כד,", "ו)", "וישם", "באגנות"]
def context82bp11 : List String := ["ורבי", "עקיבא", "פסח", "דאינו", "בא", "אלא", "מן", "החולין", "מנא", "ליה", "נפקא", "ליה", "מהא", "דאמר", "שמואל", "משום", "ר'", "אליעזר", "(ויקרא", "ז,", "לז)", "זאת", "התורה", "לעולה", "ולמנחה", "ולחטאת", "ולאשם", "ולמילואים", "ולזבח", "השלמים"]
def context82bp13 : List String := ["אלא", "סכין", "ועולה", "גופה", "מנלן", "דכתיב", "(בראשית", "כב,", "י)", "וישלח", "אברהם", "את", "ידו", "ויקח", "את", "המאכלת", "לשחוט", "את", "בנו", "והתם", "עולה", "הוא", "דכתיב", "(בראשית", "כב,", "יג)", "ויעלהו", "לעולה", "תחת", "בנו"]


def newlyRequired (source hasOtherProof : Bool) := source && !hasOtherProof

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context82bp11.drop 13).take 2 = ["דאמר", "שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context82bp11.drop 15).take 3 = ["משום", "ר'", "אליעזר"]) else
  if p = «abraham» then decide ((context82bp13.drop 9).take 7 = ["וישלח", "אברהם", "את", "ידו", "ויקח", "את", "המאכלת"]) else
  false

theorem basin (inferred : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["מה", "עולה", "טעונה", "כלי", "אף", "כל", "טעון", "כלי"]) ∧
    (newlyRequired inferred true = false) := by
  refine ⟨by decide, ?_⟩
  cases inferred <;> decide

theorem blade (s : Bool) :
    (inPassage «abraham» = true ∧
     (context82bp13.drop 0).take 2 = ["אלא", "סכין"] ∧
     (words.drop 13).take 6 = ["גבי", "זבחי", "שלמי", "ציבור", "נמי", "כתיב"] ∧
     (words.drop 22).take 2 = ["וישם", "באגנות"]) ∧
    (newlyRequired s false ≠ newlyRequired s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VesselsInTheSacrificeComparison
