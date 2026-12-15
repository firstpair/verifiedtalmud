import VerifiedTalmud.Catalog
/-! 26a:7–10. Rabbi Yoḥanan and Rabbi Elazar disagree: one says fear of the gentile is on them, the other fear of the government. The flag marks a gentile present. Rabbi Yehoshua ben Levi, from “all the men of Israel gathered as one man, ḥaverim”; anyone the model marks as deriving it is he. Rav Pinḥas also speaks in these paragraphs. -/
namespace Talmud.FearOfTheGentileOrTheKingdom
open Catalog

def paragraph7 : List String := ["וכי", "איכא", "נכרי", "בהדייהו", "מאי", "הוי", "ר'", "יוחנן", "ור'", "אלעזר", "חד", "אמר", "אימת", "נכרי", "עליהן", "וחד", "אמר", "אימת", "מלכות", "עליהן", "מאי", "בינייהו", "איכא", "בינייהו", "נכרי", "שאינו", "חשוב:"]
def paragraph8 : List String := ["וכן", "הגנבים", "שהחזירו", "את", "הכלים:", "ורמינהי", "הגנבים", "שנכנסו", "לתוך", "הבית", "אינו", "טמא", "אלא", "מקום", "דריסת", "רגלי", "הגנבים", "אמר", "רב", "פנחס", "משמיה", "(דרב)", "כשעשו", "תשובה", "דיקא", "נמי", "דקתני", "שהחזירו", "את", "הכלים", "ש\"מ:"]
def paragraph9 : List String := ["ובירושלים", "נאמנין", "על", "הקודש:", "תנא", "נאמנין", "על", "כלי", "חרס", "גסין", "לקודש", "וכל", "כך", "למה", "שאין", "עושין", "כבשונות", "בירושלים:"]
def paragraph10 : List String := ["ובשעת", "הרגל", "אף", "על", "התרומה:", "מנהני", "מילי", "אמר", "רבי", "יהושע", "בן", "לוי", "דאמר", "קרא", "(שופטים", "כ,", "יא)", "ויאסף", "כל", "איש", "ישראל", "אל", "העיר", "כאיש", "אחד", "חברים", "הכתוב", "עשאן", "כולן", "חברים:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev credible (gentilePresent : Bool) : Bool := gentilePresent
abbrev derives (p : Person) : Bool := decide (p = «rabbi-yehoshua-b-levi»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 2 = ["ור'", "אלעזר"]) else
  if p = «rav-pinehas» then decide ((words.drop 44).take 3 = ["אמר", "רב", "פנחס"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 83).take 5 = ["אמר", "רבי", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pinehas» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 12).take 3 = ["אימת", "נכרי", "עליהן"]) ∧
    (credible true = true ∧ credible false = false ∧ credible g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pinehas» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 93).take 4 = ["ויאסף", "כל", "איש", "ישראל"]) ∧
    (∀ p : Person, derives p = true → p = «rabbi-yehoshua-b-levi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.FearOfTheGentileOrTheKingdom
