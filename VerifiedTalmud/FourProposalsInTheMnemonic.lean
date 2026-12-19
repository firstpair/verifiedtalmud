import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8a:7. Align the mnemonic with the proposals in paragraphs 6, 10, 12 and 14, skipping the intervening replies. The last cue is the impure nazirite. Rav Kahana distinguishes increased stringency in the first case. Rav Hoshaya initially invokes sins as opposed to impurities in each of the next three. Subsequent challenges are outside this classification. -/
namespace Talmud.FourProposalsInTheMnemonic
open Catalog

def words : List String := ["(סימן", "ע\"ז", "יולדת", "מצורע", "נזיר", "(וכו'))"]

def context8ap9 : List String := ["אמר", "רב", "כהנא", "אנן", "חלק", "להקל", "קאמרינן", "והאי", "חלק", "להחמיר", "הוא"]
def context8ap10 : List String := ["אימא", "יולדת", "דחלק", "דמייתא", "עולה", "ויורד", "אמר", "רב", "הושעיא", "(ויקרא", "טז,", "טז)", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]
def context8ap6 : List String := ["מאי", "חלק", "דמייתי", "בעולה", "ויורד", "אימא", "ע\"ז", "ומאי", "חלק"]
def context8ap12 : List String := ["אימא", "מצורע", "אמר", "רב", "הושעיא", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]
def context8ap14 : List String := ["ואימא", "נזיר", "טמא", "דחלק", "דמייתי", "תורים", "ובני", "יונה", "אמר", "רב", "הושעיא", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]
inductive CaseKind where
  | idolatry | birth | skinDisease | nazir
  deriving DecidableEq
def cue := [CaseKind.idolatry, .birth, .skinDisease, .nazir]
def proposals := [(6, CaseKind.idolatry), (10,.birth), (12,.skinDisease), (14,.nazir)]
def initialAnswer (c : CaseKind) := c != .idolatry
def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context8ap9.drop 0).take 3 = ["אמר", "רב", "כהנא"]) else
  if p = «rav-hoshaya» then decide ((context8ap10.drop 6).take 3 = ["אמר", "רב", "הושעיא"]) else
  false

theorem textualCase  :
    ((words.drop 1).take 4 = ["ע\"ז", "יולדת", "מצורע", "נזיר"]) ∧
    (((context8ap6.drop 5).take 2 = ["אימא", "ע\"ז"] ∧ (context8ap10.drop 0).take 2 = ["אימא", "יולדת"] ∧ (context8ap12.drop 0).take 2 = ["אימא", "מצורע"] ∧ (context8ap14.drop 0).take 3 = ["ואימא", "נזיר", "טמא"]) ∧ (proposals.map Prod.snd = cue ∧ proposals.map Prod.fst = [6,10,12,14])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 2).take 3 = ["יולדת", "מצורע", "נזיר"]) ∧
    (((context8ap9.drop 7).take 4 = ["והאי", "חלק", "להחמיר", "הוא"] ∧ (context8ap10.drop 0).take 2 = ["אימא", "יולדת"] ∧ (context8ap12.drop 0).take 2 = ["אימא", "מצורע"] ∧ (context8ap14.drop 0).take 3 = ["ואימא", "נזיר", "טמא"]) ∧ (cue.filter initialAnswer = cue.drop 1 ∧ cue.filter (fun c => !initialAnswer c) = [.idolatry])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourProposalsInTheMnemonic
