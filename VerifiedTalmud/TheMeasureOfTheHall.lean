import VerifiedTalmud.Catalog
/-! 98b:9–10, 98b:11–12, 98b:13, 98b:15. Use the half-sum height for the two square plans. The larger adds two cubits along each side and forty-four square cubits of floor. The 40 by 20 example meets the calculation. Whether Rabban Shimon ben Gamliel invokes it or challenges the analogy, preserving its height while increasing one side breaks the proportion. Add the extra upper width and the total embedment at both ends, treating the two explanations as separate possible increments. Rabbi Ḥanina reconciles the accounts of Solomon’s structure by measuring from the cherubs upward. The next line compares the two regions as unoccupied. The dimensions alone determine the lower interval. -/
namespace Talmud.TheMeasureOfTheHall
open Catalog

def paragraph9 : List String := ["טרקלין", "י'", "על", "י':", "מאי", "טרקלין", "קובתא", "בי", "וורדי"]
def paragraph10 : List String := ["תאני", "וקנתיר", "שתים", "עשרה", "על", "י\"ב", "מאי", "קנתיר", "תרבץ", "אפדני:"]
def paragraph11 : List String := ["רומו", "כחצי", "ארכו", "וכחצי", "רחבו", "ראיה", "לדבר", "רשב\"ג", "אומר", "כבנין", "ההיכל:", "ראיה", "לדבר", "מאן", "קתני", "לה", "איכא", "דאמר", "רשב\"ג", "קתני", "לה", "והכי", "קאמר", "ראיה", "לדבר", "מנין", "אמר", "רשב\"ג", "הכל", "כבנין", "היכל"]
def paragraph12 : List String := ["ואיכא", "דאמר", "ת\"ק", "קתני", "לה", "ורשב\"ג", "אתמוהי", "קא", "מתמה", "והכי", "קאמר", "ליה", "[לת\"ק]", "ראיה", "מנין", "מבנין", "היכל", "אטו", "כולי", "עלמא", "כבנין", "היכל", "עבדי"]
def paragraph13 : List String := ["תניא", "אחרים", "אומרים", "רומו", "כקורותיו", "ולימא", "רומו", "כרחבו", "איבעית", "אימא", "ביתא", "מעילאי", "רווח", "ואיבעית", "אימא", "משום", "דאיכא", "בי", "כווי"]
def paragraph15 : List String := ["מאי", "קמ\"ל"]
def context98bp4 : List String := ["בית", "קטן", "שש", "על", "ח'", "גדול", "ח'", "על", "עשר", "טרקלין", "י'", "על", "י'", "רומו", "כחצי", "ארכו", "וכחצי", "רחבו", "ראיה", "לדבר", "רבן", "שמעון", "בן", "גמליאל", "אומר", "כבנין", "ההיכל:"]
def context98bp14 : List String := ["רבי", "חנינא", "נפק", "לקרייתא", "רמו", "ליה", "קראי", "אהדדי", "כתיב", "(מלכים", "א", "ו,", "ב)", "והבית", "אשר", "בנה", "המלך", "שלמה", "לה'", "ששים", "אמה", "ארכו", "ועשרים", "רחבו", "ושלשים", "אמה", "קומתו", "וכתיב", "(מלכים", "א", "ו,", "כ)", "ולפני", "הדביר", "עשרים", "אמה", "אורך", "ועשרים", "אמה", "רחב", "ועשרים", "אמה", "קומתו", "אמר", "להו", "כי", "קא", "חשיב", "משפת", "כרובים", "ולמעלה"]
def context99ap1 : List String := ["הא", "קא", "משמע", "לן", "למטה", "כלמעלה", "מה", "למעלה", "אין", "משמש", "כלום", "אף", "למטה", "אין", "משמש", "כלום"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph15

def conforms (length width height : Nat) := length + width = 2*height
def beam (base flare sockets : Nat) := base + flare + sockets

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context98bp4.drop 20).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context98bp14.drop 0).take 2 = ["רבי", "חנינא"]) else
  if p = «king-solomon» then decide ((context98bp14.drop 16).take 2 = ["המלך", "שלמה"]) else
  false

theorem twoSquares :
    ((words.drop 0).take 4 = ["טרקלין", "י'", "על", "י':"] ∧
     (words.drop 10).take 5 = ["וקנתיר", "שתים", "עשרה", "על", "י\"ב"]) ∧
    (conforms 10 10 10 ∧ conforms 12 12 12 ∧ 12*12 - 10*10 = 44) := by
  refine ⟨by decide, ?_⟩
  unfold conforms
  decide

theorem whoCites (n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 30).take 5 = ["ראיה", "לדבר", "מאן", "קתני", "לה"] ∧
     (words.drop 67).take 6 = ["אטו", "כולי", "עלמא", "כבנין", "היכל", "עבדי"]) ∧
    (conforms 40 20 30 ∧ (0 < n → ¬ conforms (40+n) 20 30)) := by
  refine ⟨by decide, ?_⟩
  unfold conforms
  omega

theorem beamLength (base flare sockets : Nat) :
    ((words.drop 76).take 5 = ["רומו", "כקורותיו", "ולימא", "רומו", "כרחבו"] ∧
     (words.drop 83).take 9 = ["ביתא", "מעילאי", "רווח", "ואיבעית", "אימא", "משום", "דאיכא", "בי", "כווי"]) ∧
    ((base < beam base flare sockets ↔ 0 < flare ∨ 0 < sockets)) := by
  refine ⟨by decide, ?_⟩
  unfold beam
  omega

theorem cherubs (below : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «king-solomon» = true ∧
     (context99ap1.drop 4).take 2 = ["למטה", "כלמעלה"] ∧
     (words.drop 92).take 2 = ["מאי", "קמ\"ל"]) ∧
    (below + 20 = 30 → below = 10 ∧ below < 20) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheMeasureOfTheHall
