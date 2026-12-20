import VerifiedTalmud.Catalog
/-! 69b:15, 69b:16. In Rava’s proposed reading of Rabbi Meir, divine ownership coexists with the redeemer’s special standing evidenced by the fifth. Separate ordinary title from authority for this purpose. Transfer only the special redemption power through the shared term holy. This is Rava’s conditional reconstruction, qualified by Rabbi Yoḥanan’s identification of the pious with Rabbi Dosa’s approach. -/
namespace Talmud.RedemptionDespiteSacredTitle
open Catalog

def paragraph15 : List String := ["קרייה", "רחמנא", "מעשרו", "ומוסיף", "חומש"]
def paragraph16 : List String := ["כרם", "רבעי", "נמי", "גמר", "קדש", "קדש", "ממעשר", "כתיב", "הכא", "(ויקרא", "יט,", "כד)", "קדש", "הלולים", "וכתיב", "גבי", "מעשר", "(ויקרא", "כז,", "ל)", "וכל", "מעשר", "הארץ", "מזרע", "הארץ", "מפרי", "העץ", "לה'", "הוא", "קדש"]
def context69bp13 : List String := ["אמר", "רבא", "אי", "לאו", "דא\"ר", "יוחנן", "צנועין", "ורבי", "דוסא", "אמרו", "דבר", "אחד", "הוה", "אמינא", "מאן", "תנא", "צנועין", "ר\"מ", "היא"]
def context69bp14 : List String := ["לאו", "אמר", "ר\"מ", "מעשר", "ממון", "גבוה", "הוא", "ואפילו", "הכי", "לענין", "פדייה", "אוקמיה", "רחמנא", "ברשותיה", "דכתיב", "(ויקרא", "כז,", "לא)", "ואם", "גאל", "יגאל", "איש", "ממעשרו", "חמשיתו", "יוסף", "עליו"]
def context69bp17 : List String := ["מה", "קדש", "דכתיב", "גבי", "מעשר", "אע\"ג", "דממון", "גבוה", "הוא", "לענין", "פדייה", "אוקמיה", "רחמנא", "ברשותיה", "אף", "האי", "קדש", "נמי", "דכתיב", "גבי", "כרם", "רבעי", "אע\"ג", "דלאו", "ממון", "דידיה", "הוא", "לענין", "אחולי", "אוקמיה", "רחמנא", "ברשותיה"]
def words : List String := paragraph15 ++ paragraph16

def mayRedeem (title statutory : Bool) := title || statutory
def transfers (tithe sharedTerm : Bool) := tithe && sharedTerm

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context69bp13.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context69bp13.drop 4).take 2 = ["דא\"ר", "יוחנן"]) else
  if p = «rabbi-dosa» then decide ((context69bp13.drop 7).take 2 = ["ורבי", "דוסא"]) else
  if p = «rabbi-meir» then decide ((context69bp14.drop 1).take 2 = ["אמר", "ר\"מ"]) else
  false

theorem hisTithe (special : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (context69bp14.drop 3).take 4 = ["מעשר", "ממון", "גבוה", "הוא"] ∧
     (words.drop 0).take 5 = ["קרייה", "רחמנא", "מעשרו", "ומוסיף", "חומש"]) ∧
    ((mayRedeem false special = true ↔ special = true) ∧ mayRedeem false true = mayRedeem true false) := by
  refine ⟨by decide, ?_⟩
  cases special <;> decide

theorem analogy (tithe common : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (context69bp17.drop 14).take 8 = ["אף", "האי", "קדש", "נמי", "דכתיב", "גבי", "כרם", "רבעי"] ∧
     (words.drop 8).take 4 = ["גמר", "קדש", "קדש", "ממעשר"] ∧
     (words.drop 17).take 2 = ["קדש", "הלולים"] ∧
     (words.drop 33).take 2 = ["הוא", "קדש"]) ∧
    (mayRedeem false (transfers tithe common) = true ↔ tithe = true ∧ common = true) := by
  refine ⟨by decide, ?_⟩
  cases tithe <;> cases common <;> decide

end Talmud.RedemptionDespiteSacredTitle
