import VerifiedTalmud.Catalog
/-! 8b:3. TEXT The same attribution is repeated immediately before the denial of personal assent. -/
namespace Talmud.ReportedPrayer
open Catalog

def words : List String := ["רבי", "חנינא", "בן", "גמליאל", "משום", "אבותיו", "אומר", "מתפלל", "שמנה", "עשרה", "מפני", "שצ\"ל", "הבדלה", "בחונן", "הדעת", "אמר", "ר\"נ", "בר", "יצחק", "איהו", "אמר", "משום", "אבותיו", "וליה", "לא", "ס\"ל"]

def reports (p q : Person) := p = «rabbi-hanina-b-gamliel» ∧ q = «rav-nahman-b-yitzhak» ∧ words[1]? = some "חנינא" ∧
  words[18]? = some "יצחק"

theorem repeats : reports «rabbi-hanina-b-gamliel» «rav-nahman-b-yitzhak» ∧ (words.drop 4).take 2 = ["משום","אבותיו"] ∧
    (words.drop 4).take 2 = (words.drop 21).take 2 := by unfold reports; decide

theorem personal : reports «rabbi-hanina-b-gamliel» «rav-nahman-b-yitzhak» ∧ (words.drop 8).take 2 = ["שמנה","עשרה"] ∧
    words.drop 23 = ["וליה","לא","ס\"ל"] := by unfold reports; decide

end Talmud.ReportedPrayer
