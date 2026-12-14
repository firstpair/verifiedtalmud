import VerifiedTalmud.Catalog
/-! 6a:5–8. Number the months from Nisan (1) to Adar (12). The first rain comes in Marḥeshvan (8) and the last in Nisan (1); rain after Nisan has ended is no sign of blessing. With the same numbering: Rabbi Meir (ר״מ) puts it in Marḥeshvan, the Sages in Kislev (9). Rav Nehilai bar Idi, in Shmuel’s name, explains malkosh; he is taken to be the catalog’s Rav Ḥanilai bar Idi, a variant spelling. -/
namespace Talmud.FirstRainInKislevForTheSages
open Catalog

def paragraph5 : List String := ["ת\"ר", "יורה", "במרחשון", "ומלקוש", "בניסן", "אתה", "אומר", "יורה", "במרחשון", "ומלקוש", "בניסן", "או", "אינו", "אלא", "יורה", "בתשרי", "ומלקוש", "באייר", "ת\"ל", "בעתו"]
def paragraph6 : List String := ["מלקוש", "אמר", "רב", "נהילאי", "בר", "אידי", "אמר", "שמואל", "דבר", "שמל", "קשיותיהן", "של", "ישראל", "דבי", "ר'", "ישמעאל", "תנא", "דבר", "שממלא", "תבואה", "בקשיה", "במתניתא", "תנא", "דבר", "שיורד", "על", "המלילות", "ועל", "הקשין"]
def paragraph7 : List String := ["ת\"ר", "יורה", "במרחשון", "ומלקוש", "בניסן", "אתה", "אומר", "יורה", "במרחשון", "או", "אינו", "אלא", "בחדש", "כסליו", "ת\"ל", "(דברים", "יא,", "יד)", "בעתו", "יורה", "ומלקוש", "מה", "מלקוש", "בעתו", "אף", "יורה", "בעתו", "(כיון", "שיצא", "ניסן", "וירדו", "גשמים", "אינו", "סימן", "ברכה)"]
def paragraph8 : List String := ["תניא", "אידך", "יורה", "במרחשון", "ומלקוש", "בניסן", "דברי", "ר\"מ", "וחכמים", "אומרים", "יורה", "בכסליו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev blessedRain (month : Nat) : Bool := decide (month ≥ 8) || decide (month ≤ 1)
abbrev firstRainMonth (sages : Bool) : Nat := if sages then 9 else 8

def inPassage (p : Person) : Bool :=
  if p = «rav-hanilai-b-idi» then decide ((words.drop 22).take 4 = ["רב", "נהילאי", "בר", "אידי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 3 = ["אמר", "שמואל", "דבר"]) else
  if p = «rabbi-meir» then decide ((words.drop 90).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 4 = ["יורה", "במרחשון", "ומלקוש", "בניסן"]) ∧
    (blessedRain 8 = true ∧ blessedRain 1 = true ∧ blessedRain 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 92).take 4 = ["וחכמים", "אומרים", "יורה", "בכסליו"]) ∧
    (firstRainMonth true = 9 ∧ firstRainMonth false = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstRainInKislevForTheSages
