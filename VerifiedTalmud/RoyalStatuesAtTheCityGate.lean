import VerifiedTalmud.Catalog
/-! 40b:13–14. The first flag marks Rabbi Meir, who takes the minority into account, the second a statue of the kind worshipped once a year. Rabbi Yitzḥak bar Yosef cites Rabbi Yoḥanan; the Hebrew writes א״ר, read here as Rav Yitzḥak bar Yosef. Shmuel, cited by Rav Yehuda, limits the dispute to royal statues, and Rabbi Yoḥanan, cited by Rabba bar bar Ḥana, to those at the city gate. Other statues are permitted on every view. -/
namespace Talmud.RoyalStatuesAtTheCityGate
open Catalog

def paragraph13 : List String := ["גמ׳", "אי", "דנעבדין", "פעם", "אחת", "בשנה", "מאי", "טעמא", "דרבנן", "א\"ר", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "במקומו", "של", "ר\"מ", "היו", "עובדין", "אותה", "פעם", "אחת", "בשנה", "ור\"מ", "דחייש", "למיעוטא", "גזר", "שאר", "מקומות", "אטו", "אותו", "מקום", "ורבנן", "דלא", "חיישי", "למיעוטא", "לא", "גזרו", "שאר", "מקומות", "אטו", "אותו", "מקום"]
def paragraph14 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "באנדרטי", "של", "מלכים", "שנינו", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "ובעומדין", "על", "פתח", "מדינה", "שנינו"]

def words : List String := paragraph13 ++ paragraph14
abbrev statueForbidden (meirView royalAtGate : Bool) := royalAtGate && meirView

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 10).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["יוחנן", "במקומו"]) else
  if p = «rabbi-meir» then decide ((words.drop 17).take 1 = ["ר\"מ"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 44).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 47).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 54).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 15).take 9 = ["במקומו", "של", "ר\"מ", "היו", "עובדין", "אותה", "פעם", "אחת", "בשנה"]) ∧
    (statueForbidden true true = true ∧ statueForbidden false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 49).take 4 = ["באנדרטי", "של", "מלכים", "שנינו"]) ∧
    (statueForbidden m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RoyalStatuesAtTheCityGate
