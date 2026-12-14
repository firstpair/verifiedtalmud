import VerifiedTalmud.Catalog
/-! 42a:9–11. The first flag marks a war against brothers, the second capture; against enemies, unlike brothers, one who falls into their hands is shown no mercy. The first flag marks a human champion, the second his fall; when he fell by the sword his army fell with him. -/
namespace Talmud.ChampionsOfFleshAndBlood
open Catalog

def paragraph9 : List String := ["בלשון", "הקודש", "(דברים", "כ,", "ג)", "ואמר", "אליהם", "שמע", "ישראל", "וגו'", "על", "אויביכם", "ולא", "על", "אחיכם", "לא", "יהודה", "על", "שמעון", "ולא", "שמעון", "על", "בנימין", "שאם", "תפלו", "בידם", "ירחמו", "עליכם", "כמה", "שנאמר", "(דברי", "הימים", "ב", "כח,", "טו)", "ויקומו", "האנשים", "אשר", "נקבו", "בשמות", "ויחזיקו", "בשביה", "וכל", "מערומיהם", "הלבישו", "מן", "השלל", "וילבישום", "וינעילום", "ויאכילום", "וישקום", "ויסכום", "וינהלום", "בחמורים", "לכל", "כושל", "ויביאום", "יריחו", "עיר", "התמרים", "אצל", "אחיהם", "וישובו", "שומרון", "וגו'", "על", "אויביכם", "אתם", "הולכים", "שאם", "תפלו", "בידם", "אין", "מרחמין", "עליכם"]
def paragraph10 : List String := ["(דברים", "כ,", "ג)", "אל", "ירך", "'", "לבבכם", "אל", "תיראו", "ואל", "תחפזו", "וגו'", "אל", "ירך", "לבבכם", "מפני", "צהלת", "סוסים", "וציחצוח", "חרבות", "אל", "תיראו", "מפני", "הגפת", "תריסין", "ושפעת", "הקלגסין", "אל", "תחפזו", "מקול", "קרנות", "אל", "תערצו", "מפני", "קול", "צווחות"]
def paragraph11 : List String := ["(דברים", "כ,", "ד)", "כי", "ה'", "אלהיכם", "ההולך", "עמכם", "הם", "באין", "בנצחונו", "של", "בשר", "ודם", "ואתם", "באים", "בנצחונו", "של", "מקום", "פלשתים", "באו", "בנצחונו", "של", "גלית", "מה", "היה", "סופו", "לסוף", "נפל", "בחרב", "ונפלו", "עמו", "בני", "עמון", "באו", "בנצחונו", "של", "שובך", "מה", "היה", "סופו", "לסוף", "נפל", "בחרב", "ונפלו", "עמו", "ואתם", "אי", "אתם", "כן", "כי", "ה'", "אלהיכם", "ההולך", "עמכם", "להלחם", "לכם", "וגו'", "זה", "מחנה", "הארון"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mercyOnCaptives (againstBrothers captured : Bool) := againstBrothers || !captured
abbrev armyFalls (championOfFlesh championFell : Bool) := championOfFlesh && championFell

def inPassage (p : Person) : Bool :=
  if p = «goliath» then decide ((words.drop 133).take 2 = ["של", "גלית"]) else
  if p = «shovach» then decide ((words.drop 147).take 2 = ["של", "שובך"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «goliath» = true ∧
     inPassage «shovach» = true ∧
     (words.drop 10).take 5 = ["על", "אויביכם", "ולא", "על", "אחיכם"]) ∧
    (mercyOnCaptives b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «goliath» = true ∧
     inPassage «shovach» = true ∧
     (words.drop 130).take 13 = ["פלשתים", "באו", "בנצחונו", "של", "גלית", "מה", "היה", "סופו", "לסוף", "נפל", "בחרב", "ונפלו", "עמו"]) ∧
    (armyFalls true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ChampionsOfFleshAndBlood
