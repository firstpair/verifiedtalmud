import VerifiedTalmud.Catalog
/-! 36b:11–13. Their time of joy: from Shavuot to Sukkot one brings and recites; the flags mark the two bounds. Yes, the doubled word includes it; “poor man’s bread” excludes only matza boiled after baking, marked by the second flag. -/
namespace Talmud.JoyOfFirstFruitsAndSolomonsMatza
open Catalog

def paragraph11 : List String := ["ורבי", "שמעון", "נהי", "דהיקיש", "לית", "ליה", "שמחה", "מיהא", "מיכתב", "כתיבא", "בהו", "דכתי'", "(דברים", "כו,", "יא)", "ושמחת", "בכל", "הטוב"]
def paragraph12 : List String := ["ההוא", "לזמן", "שמחה", "הוא", "דאתא", "דתנן", "מעצרת", "ועד", "החג", "מביא", "וקורא", "מהחג", "ועד", "חנוכה", "מביא", "ואינו", "קורא"]
def paragraph13 : List String := ["תנו", "רבנן", "לחם", "עוני", "פרט", "לחלוט", "ולאשישה", "יכול", "לא", "יצא", "אדם", "ידי", "חובתו", "אלא", "בפת", "הדראה", "ת\"ל", "מצות", "מצות", "ריבה", "ואפילו", "כמצות", "של", "שלמה", "א\"כ", "מה", "ת\"ל", "לחם", "עוני", "פרט", "לחלוט", "ולאשישה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev bringsAndReads (afterShavuot beforeSukkot : Bool) := afterShavuot && beforeSukkot
abbrev fulfills (matza boiledAfter : Bool) := matza && !boiledAfter

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ורבי", "שמעון", "נהי"]) else
  if p = «king-solomon» then decide ((words.drop 57).take 2 = ["של", "שלמה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 24).take 5 = ["מעצרת", "ועד", "החג", "מביא", "וקורא"]) ∧
    (bringsAndReads true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 55).take 4 = ["ואפילו", "כמצות", "של", "שלמה"]) ∧
    (fulfills true false = true ∧ fulfills m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.JoyOfFirstFruitsAndSolomonsMatza
