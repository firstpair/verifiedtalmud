import VerifiedTalmud.Catalog
/-! 70b:9–10. The first flag records that he ate meat and wine, the second that he was engaged in a mitzva. Being occupied with a mitzva, he will not be drawn after it. No fewer than ten men go up, with bread of grain and legumes only; Rabbi Ḥiyya bar Abba’s advice to his sons, to go early, reconciles night and day. -/
namespace Talmud.IntercalationMealAndTheRebelliousSon
open Catalog

def paragraph9 : List String := ["אכל", "בעיבור", "החודש:", "למימרא", "דבשר", "ויין", "מסקו", "והתניא", "אין", "עולין", "לה", "אלא", "בפת", "דגן", "וקטנית", "בלבד", "הא", "קמ\"ל", "אע\"ג", "דאין", "עולין", "לה", "אלא", "בפת", "וקטנית", "ואיהו", "אסיק", "בשר", "ויין", "ואכל", "כיון", "דבמצוה", "קא", "עסיק", "לא", "ממשיך"]
def paragraph10 : List String := ["תנו", "רבנן", "אין", "עולין", "בעיבור", "החודש", "פחות", "מעשרה", "בני", "אדם", "ואין", "עולין", "לה", "אלא", "בפת", "דגן", "וקטנית", "ואין", "עולין", "לה", "אלא", "לאור", "עיבורו", "ואין", "עולין", "לה", "ביום", "אלא", "בלילה", "והתניא", "אין", "עולין", "לה", "בלילה", "אלא", "ביום", "כדאמר", "רבי", "חייא", "בר", "אבא", "לבניה", "אחריפו", "ועולו", "אחריפו", "ופוקו", "כי", "היכי", "דלישמעו", "בכו", "אינשי:"]

def words : List String := paragraph9 ++ paragraph10
abbrev rebellious (meatAndWine mitzvah : Bool) := meatAndWine && !mitzvah
abbrev validAscent (tenMen breadAndLegumes : Bool) := tenMen && breadAndLegumes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 72).take 5 = ["כדאמר", "רבי", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 30).take 6 = ["כיון", "דבמצוה", "קא", "עסיק", "לא", "ממשיך"]) ∧
    (rebellious m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 38).take 8 = ["אין", "עולין", "בעיבור", "החודש", "פחות", "מעשרה", "בני", "אדם"]) ∧
    (validAscent true true = true ∧ validAscent false true = false ∧ validAscent true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntercalationMealAndTheRebelliousSon
