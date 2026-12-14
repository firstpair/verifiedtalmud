import VerifiedTalmud.Catalog
/-! 55a:17–18. The first flag marks Dan and the second the Cave of Pamyas. Rabbi Yoḥanan derives the name from Dan; Rabbi Abba and Rabbi Yitzḥak identify Leshem, renamed Dan, with Pamyas, so both descriptions hold. The first flag marks the vow and the second water from anywhere in the Jordan. Since the Jordan issues from that cave, the vow covers the whole river. Rav Kahana, who states this, is left unnamed until the catalog separates the Rav Kahanas. -/
namespace Talmud.JordanFromDanAndPamyas
open Catalog

def paragraph17 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "למה", "נקרא", "שמו", "ירדן", "שיורד", "מדן", "א\"ל", "ר'", "אבא", "לרב", "אשי", "אתון", "מהתם", "מתניתו", "לה", "אנן", "מהכא", "מתנינן", "לה", "(שופטים", "יח,", "כג)", "ויקראו", "לו", "ללשם", "דן", "בשם", "דן", "אביהם", "וא\"ר", "יצחק", "לשם", "זו", "פמייס", "ותניא", "יוצא", "ירדן", "ממערת", "פמייס"]
def paragraph18 : List String := ["אמר", "רב", "כהנא", "זכרותיה", "דירדנא", "ממערת", "פמייס", "היכא", "דאמר", "לא", "שתינא", "מים", "ממערת", "פמייס", "איתסר", "ליה", "בכוליה", "ירדנא"]

def words : List String := paragraph17 ++ paragraph18
abbrev jordanSource (fromDan fromPamyas : Bool) := fromDan && fromPamyas
abbrev vowCovers (vowedPamyas jordanWater : Bool) := vowedPamyas

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rabbi-abba» then decide ((words.drop 14).take 3 = ["אבא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 36).take 2 = ["יצחק", "לשם"]) else
  false

theorem textualCase (d p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 28).take 4 = ["ויקראו", "לו", "ללשם", "דן"]) ∧
    (jordanSource true true = true ∧ jordanSource false p = false ∧ jordanSource d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 54).take 9 = ["לא", "שתינא", "מים", "ממערת", "פמייס", "איתסר", "ליה", "בכוליה", "ירדנא"]) ∧
    (vowCovers true j = true ∧ vowCovers false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.JordanFromDanAndPamyas
