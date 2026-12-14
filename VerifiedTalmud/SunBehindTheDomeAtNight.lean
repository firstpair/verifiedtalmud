import VerifiedTalmud.Catalog
/-! 25b:1–3. The first flag marks a north side that is enclosed, as Rabbi Yehoshua holds when he compares the world to a dome; the second marks the night. Rabbi Eliezer, who compares the world to a veranda open to the north, has the first flag false, so the sun never passes there. The verse is read as naming the southern, northern, western and eastern sides, one phrase each. -/
namespace Talmud.SunBehindTheDomeAtNight
open Catalog

def paragraph1 : List String := ["לאכסדרה", "הוא", "דומה", "ורוח", "צפונית", "אינה", "מסובבת", "וכיון", "שהגיעה", "חמה", "אצל", "קרן", "מערבית", "צפונית", "נכפפת", "ועולה", "למעלה", "מן", "הרקיע", "ורבי", "יהושע", "אומר", "עולם", "לקובה", "הוא", "דומה", "ורוח", "צפונית", "מסובבת", "וכיון", "שחמה", "מגעת", "לקרן", "מערבית", "צפונית", "מקפת", "וחוזרת", "אחורי", "כיפה"]
def paragraph2 : List String := ["שנאמר", "(קהלת", "א,", "ו)", "הולך", "אל", "דרום", "וסובב", "אל", "צפון", "וגו'", "הולך", "אל", "דרום", "ביום", "וסובב", "אל", "צפון", "בלילה", "סובב", "סובב", "הולך", "הרוח", "ועל", "סביבותיו", "שב", "הרוח", "אלו", "פני", "מזרח", "ופני", "מערב", "שפעמים", "מסבבתן", "ופעמים", "מהלכתן"]
def paragraph3 : List String := ["הוא", "היה", "אומר", "אתאן", "לר'", "אליעזר", "(איוב", "לז,", "ט)", "מן", "החדר", "תבא", "סופה", "זו", "רוח", "דרומית", "וממזרים", "קרה", "זו", "רוח", "צפונית", "מנשמת", "אל", "יתן", "קרח", "זו", "רוח", "מערבית", "ורחב", "מים", "במוצק", "זו", "רוח", "מזרחית"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev passesNorth (northEnclosed atNight : Bool) := northEnclosed && atNight
abbrev windsNamed (south north west east : Nat) : Nat := south + north + west + east

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 19).take 3 = ["ורבי", "יהושע", "אומר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 79).take 2 = ["לר'", "אליעזר"]) else
  false

theorem textualCase (n e : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 10 = ["ורבי", "יהושע", "אומר", "עולם", "לקובה", "הוא", "דומה", "ורוח", "צפונית", "מסובבת"]) ∧
    (passesNorth false n = false ∧ passesNorth true true = true ∧ passesNorth e false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 88).take 8 = ["זו", "רוח", "דרומית", "וממזרים", "קרה", "זו", "רוח", "צפונית"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → windsNamed a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold windsNamed
  omega

end Talmud.SunBehindTheDomeAtNight
