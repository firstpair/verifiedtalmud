import VerifiedTalmud.Catalog
/-! 35a:10–11. Rabbi Eliezer says he is examined even at the third emission, for the sake of the offering. The first flag is the purpose of the offering; the second that the particle “et” is expounded. Rabbi Eliezer of the mishna is taken to be Rabbi Eliezer ben Hyrcanus. All agree the examination concerns the offering; the Rabbis do not expound the “et” particles and Rabbi Eliezer does, so without that exposition there is no third examination. -/
namespace Talmud.ThirdDischargeExamined
open Catalog

def paragraph10 : List String := ["תא", "שמע", "רבי", "אליעזר", "אומר", "אף", "בשלישי", "בודקין", "אותו", "מפני", "הקרבן", "מכלל", "דתנא", "קמא", "מפני", "הטומאה", "קאמר"]
def paragraph11 : List String := ["לא", "דכולי", "עלמא", "לקרבן", "והכא", "באתים", "קא", "מיפלגי", "רבנן", "לא", "דרשי", "אתים", "ורבי", "אליעזר", "דריש", "אתים"]

def words : List String := paragraph10 ++ paragraph11
abbrev examineThird (forOffering derivesEtim : Bool) := forOffering && derivesEtim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 6 = ["אף", "בשלישי", "בודקין", "אותו", "מפני", "הקרבן"]) ∧
    (examineThird true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 8 = ["רבנן", "לא", "דרשי", "אתים", "ורבי", "אליעזר", "דריש", "אתים"]) ∧
    (examineThird o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ThirdDischargeExamined
