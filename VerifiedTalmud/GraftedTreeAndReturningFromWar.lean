import VerifiedTalmud.Catalog
/-! 43b:12–13. View 1 follows Rav Naḥman bar Yitzḥak, view 2 Rav Dimi’s report. Rabban Shimon ben Gamliel, who permits layering a tree in vegetables in the name of Rabbi Yehuda ben Gamda, is taken as the second of that name. The Mishnah follows Rabbi Eliezer ben Yaakov, who reads planting literally, so under view 2 grafting does not count. Which Rabbi Eliezer ben Yaakov is meant is not settled. -/
namespace Talmud.GraftedTreeAndReturningFromWar
open Catalog

def paragraph12 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "במבריך", "אילן", "בירק", "והאי", "תנא", "הוא", "דתניא", "המבריך", "אילן", "בירק", "רבן", "שמעון", "בן", "גמליאל", "מתיר", "משום", "רבי", "יהודה", "בן", "גמדא", "איש", "כפר", "עכו", "וחכמים", "אוסרין"]
def paragraph13 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "יוחנן", "הא", "מני", "רבי", "אליעזר", "בן", "יעקב", "היא", "לא", "אמר", "רבי", "אליעזר", "בן", "יעקב", "התם", "כרם", "כמשמעו", "הכא", "נמי", "נטע", "כמשמעו", "נוטע", "אין", "מבריך", "ומרכיב", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev returnsForTree (view : Nat) (planted grafted : Bool) := planted || (decide (view = 1) && grafted)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 15).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rav-dimi» then decide ((words.drop 32).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 8 = ["המבריך", "אילן", "בירק", "רבן", "שמעון", "בן", "גמליאל", "מתיר"]) ∧
    (returnsForTree 1 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 5 = ["נוטע", "אין", "מבריך", "ומרכיב", "לא"]) ∧
    (returnsForTree 2 false true = false ∧ returnsForTree 2 true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GraftedTreeAndReturningFromWar
