import VerifiedTalmud.Catalog
/-! 55b:13–14. The flags say each report is accurate. Conflicting reports cannot both be accurate. Rabba bar bar Ḥana reports it as completion and Rav Dimi as the initial stage. A true flag stands for completion. -/
namespace Talmud.TwoReportsOfYohanan
open Catalog

def paragraph13 : List String := ["כי", "אתא", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "גמר", "ביאה", "בשפחה", "חרופה", "זו", "הכנסת", "עטרה", "מתיב", "רב", "ששת", "שכבת", "זרע", "אינו", "חייב", "אלא", "על", "ביאת", "המירוק", "מאי", "לאו", "מירוק", "גיד", "לא", "מירוק", "עטרה"]
def paragraph14 : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "העראה", "זו", "הכנסת", "עטרה", "אמרו", "ליה", "והא", "רבה", "בר", "בר", "חנה", "לא", "אמר", "הכי", "אמר", "להו", "או", "איהו", "שקראי", "או", "אנא", "שקרי"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 2).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rav-sheshet» then decide ((words.drop 18).take 1 = ["ששת"]) else
  if p = «rav-dimi» then decide ((words.drop 37).take 1 = ["דימי"]) else
  false

theorem textualCase (mine his : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 56).take 6 = ["או", "איהו", "שקראי", "או", "אנא", "שקרי"]) ∧
    ((mine && his) = false → mine = false ∨ his = false) := by
  refine ⟨by decide, ?_⟩
  cases mine <;> cases his <;> decide

theorem consequence (rabbah dimi : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 9).take 7 = ["גמר", "ביאה", "בשפחה", "חרופה", "זו", "הכנסת", "עטרה"]) ∧
    (rabbah = true → dimi = false → rabbah ≠ dimi) := by
  refine ⟨by decide, ?_⟩
  cases rabbah <;> cases dimi <;> decide

end Talmud.TwoReportsOfYohanan
