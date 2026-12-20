import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.AshesOrASlopingSite
/-! 106a:3. Compare the transmitted names directly. Zevachim adds the epithet “the Galilean” after Yose. Yoma writes Yose without the epithet. Leave the shorter designation as transmitted. Compare the final three words in each report attributed to Eliezer ben Yaakov. The two preceding quotations differ in length. -/
namespace Talmud.RavasParallelAboutTheAshes
open Catalog

def words : List String := ["אמר", "רבא", "מאן", "תנא", "דפליג", "עליה", "דר'", "יוסי", "הגלילי", "ר'", "אליעזר", "בן", "יעקב", "היא", "דתניא", "(ויקרא", "ד,", "יב)", "על", "שפך", "הדשן", "ישרף", "שיהא", "שם", "דשן", "(שיקדים", "לשם", "דשן)", "ר'", "אליעזר", "בן", "יעקב", "אומר", "שיהא", "מקומו", "משופך"]


def commonOpening := words.take 8
def conclusion := words.drop 33
def other := AshesOrASlopingSite.words

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 7).take 2 = ["יוסי", "הגלילי"]) else
  if p = «eliezer-ben-yaakov-yoma-68b» then decide ((words.drop 10).take 3 = ["אליעזר", "בן", "יעקב"]) else
  false

theorem theEpithet :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «eliezer-ben-yaakov-yoma-68b» = true ∧
     (words.drop 0).take 13 = ["אמר", "רבא", "מאן", "תנא", "דפליג", "עליה", "דר'", "יוסי", "הגלילי", "ר'", "אליעזר", "בן", "יעקב"]) ∧
    (commonOpening = AshesOrASlopingSite.opening ∧ words[8]? = some "הגלילי" ∧ words[8]? ≠ other[8]? ∧ (words.drop 9).take 4 = (other.drop 8).take 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem theSameThreeWords :
    (inPassage «eliezer-ben-yaakov-yoma-68b» = true ∧
     (words.drop 29).take 7 = ["אליעזר", "בן", "יעקב", "אומר", "שיהא", "מקומו", "משופך"]) ∧
    (conclusion.length = 3 ∧ conclusion = AshesOrASlopingSite.close ∧ words.length = other.length + 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasParallelAboutTheAshes
