import VerifiedTalmud.Catalog
/-! 7b:2–3. The first flag marks consecration for the altar, the second for Temple maintenance. The baraita reads “it shall not be accepted” as excluding the altar, whether by vow or by gift; maintenance remains open. Rabbi is Rabbi Yehuda HaNasi. The first flag selects Rabbi’s view (false gives the first tanna, who flogs in every case); the second marks consecration so that its price buys libations. Rabbi flogs only where the animal itself would be offered and accepted. -/
namespace Talmud.BlemishedGiftOnlyForUpkeep
open Catalog

def paragraph2 : List String := ["יכול", "אפי'", "קדשי", "מזבח", "תלמוד", "לומר", "(ויקרא", "כב,", "כג)", "ולנדר", "לא", "ירצה", "זה", "קדשי", "מזבח", "ואין", "לי", "אלא", "נדר", "נדבה", "מנין", "ת\"ל", "נדבה", "רבי", "אומר", "לא", "ירצה", "בהרצאת", "גופו", "הכתוב", "מדבר"]
def paragraph3 : List String := ["היינו", "תנא", "קמא", "מאי", "לאו", "בהא", "קמיפלגי", "דתנא", "קמא", "סבר", "אפי'", "אקדשיה", "לדמי", "נסכים", "נמי", "לקי", "ורבי", "סבר", "בהרצאת", "גופו", "נמי", "לקי", "אבל", "בדמי", "נסכים", "לא", "לקי", "ש\"מ"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayConsecrateBlemished (forAltar forUpkeep : Bool) := forUpkeep && !forAltar
abbrev floggedForBlemished (rabbiView forLibationMoney : Bool) := !rabbiView || !forLibationMoney

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 23).take 4 = ["רבי", "אומר", "לא", "ירצה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 6 = ["ולנדר", "לא", "ירצה", "זה", "קדשי", "מזבח"]) ∧
    (mayConsecrateBlemished true u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 47).take 11 = ["ורבי", "סבר", "בהרצאת", "גופו", "נמי", "לקי", "אבל", "בדמי", "נסכים", "לא", "לקי"]) ∧
    (floggedForBlemished true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BlemishedGiftOnlyForUpkeep
