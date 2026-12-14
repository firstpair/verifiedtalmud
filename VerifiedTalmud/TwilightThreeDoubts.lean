import VerifiedTalmud.Catalog
/-! 34b:1–3. Number the three possibilities from zero. The baraita applies the stringencies of both days. Let h be the walking time for half a mil and m for a mil at the same pace. -/
namespace Talmud.TwilightThreeDoubts
open Catalog

def paragraph1 : List String := ["מפני", "מה", "אמרו", "אין", "טומנין", "בדבר", "המוסיף", "הבל", "ואפילו", "מבעוד", "יום", "גזירה", "שמא", "יטמין", "ברמץ", "שיש", "בה", "גחלת", "אמר", "ליה", "אביי", "ויטמין", "גזירה", "שמא", "יחתה", "בגחלים:"]
def paragraph2 : List String := ["ת\"ר", "ביה\"ש", "ספק", "מן", "היום", "ומן", "הלילה", "ספק", "כולו", "מן", "היום", "ספק", "כולו", "מן", "הלילה", "מטילין", "אותו", "לחומר", "שני", "ימים"]
def paragraph3 : List String := ["ואיזהו", "בין", "השמשות", "משתשקע", "החמה", "כ\"ז", "שפני", "מזרח", "מאדימין", "הכסיף", "התחתון", "ולא", "הכסיף", "העליון", "בין", "השמשות", "הכסיף", "העליון", "והשוה", "לתחתון", "זהו", "לילה", "דברי", "רבי", "יהודה", "ר'", "נחמיה", "אומר", "כדי", "שיהלך", "אדם", "משתשקע", "החמה", "חצי", "מיל", "רבי", "יוסי", "אומר", "בין", "השמשות", "כהרף", "עין", "זה", "נכנס", "וזה", "יוצא", "ואי", "אפשר", "לעמוד", "עליו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 68).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 72).take 1 = ["נחמיה"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 28).take 13 = ["ספק", "מן", "היום", "ומן", "הלילה", "ספק", "כולו", "מן", "היום", "ספק", "כולו", "מן", "הלילה"]) ∧
    (c < 3 → c = 0 ∨ c = 1 ∨ c = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h m : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 74).take 7 = ["כדי", "שיהלך", "אדם", "משתשקע", "החמה", "חצי", "מיל"]) ∧
    (2*h = m → h + h = m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwilightThreeDoubts
