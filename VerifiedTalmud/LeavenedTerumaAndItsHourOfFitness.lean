import VerifiedTalmud.Catalog
/-! 33a:9–11. The first flag marks produce the priest could only burn, the second an earlier time when it was fit. Rav Naḥman bar Yitzḥak reads the verse as giving to him and not to his fire. Impure produce once had an hour of fitness, so separating it takes effect. Grain that leavened while still attached never had one. -/
namespace Talmud.LeavenedTerumaAndItsHourOfFitness
open Catalog

def paragraph9 : List String := ["מנא", "הני", "מילי", "אמר", "רב", "נחמן", "בר", "יצחק", "אמר", "קרא", "(דברים", "יח,", "ד)", "תתן", "לו", "ולא", "לאורו"]
def paragraph10 : List String := ["מתיב", "רב", "הונא", "בריה", "דרב", "יהושע", "אין", "תורמין", "מן", "הטמאה", "לטהורה", "ואם", "תרם", "בשוגג", "תרומתו", "תרומה", "ואמאי", "לימא", "לו", "ולא", "לאורו", "לא", "קשיא", "התם", "היתה", "לו", "שעת", "הכושר", "הכא", "לא", "היתה", "לו", "שעת", "הכושר"]
def paragraph11 : List String := ["ודלא", "היתה", "לו", "שעת", "הכושר", "היכי", "דמי", "כגון", "דאחמיץ", "במחובר", "אבל", "אחמיץ", "בתלוש", "הכי", "נמי", "דקדשה", "א\"ל", "אין", "(דניאל", "ד,", "יד)", "בגזירת", "עירין", "פתגמא", "ובמאמר", "קדישין", "שאילתא", "וכן", "מורין", "בבי", "מדרשא", "כוותי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev becomesTeruma (unfitNow hadFitPeriod : Bool) := !unfitNow || hadFitPeriod

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 3).take 7 = ["אמר", "רב", "נחמן", "בר", "יצחק", "אמר", "קרא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 17).take 6 = ["מתיב", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 13).take 4 = ["תתן", "לו", "ולא", "לאורו"]) ∧
    (becomesTeruma true false = false ∧ becomesTeruma false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 40).take 11 = ["התם", "היתה", "לו", "שעת", "הכושר", "הכא", "לא", "היתה", "לו", "שעת", "הכושר"]) ∧
    (becomesTeruma true true = true ∧ becomesTeruma u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.LeavenedTerumaAndItsHourOfFitness
