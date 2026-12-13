import VerifiedTalmud.Catalog
/-! 9b:16. TEXT Nine short months and a proposed explanation. -/
namespace Talmud.ShortMonths
open Catalog

def words : List String := ["ואף", "רבי", "סבר", "לה", "כרב", "הונא", "דתניא", "מעשה", "ועשה", "רבי", "(כרב", "הונא)", "תשעה", "חסירים", "ונראה", "חודש", "בזמנו", "והיה", "רבי", "תמיה", "ואומר", "עשינו", "תשעה", "חסירין", "ונראה", "חודש", "בזמנו", "אמר", "לפניו", "ר'", "שמעון", "בר", "רבי", "שמא", "שנה", "מעוברת", "היתה"]

def dialogue (a b : Person) := a = «rabi» ∧ b = «rabbi-shimon-b-rabbi» ∧ words[9]? = some "רבי" ∧
  (words.drop 30).take 3 = ["שמעון","בר","רבי"]

theorem repeats : dialogue «rabi» «rabbi-shimon-b-rabbi» ∧ words[12]? = some "תשעה" ∧ words[12]? = words[22]? ∧
    words[13]? ≠ words[23]? ∧ (words.drop 14).take 3 = (words.drop 24).take 3 := by
  unfold dialogue; decide

theorem possible : dialogue «rabi» «rabbi-shimon-b-rabbi» ∧ words.drop 33 = ["שמא","שנה","מעוברת","היתה"] := by
  unfold dialogue; decide

end Talmud.ShortMonths
