import VerifiedTalmud.Catalog
/-! 96b:1–2. For the Passover in Egypt the leaven prohibition lasted one day; for later generations it lasts seven. egypt marks the Passover in Egypt. The lamb was eaten one night both in Egypt and in later generations; the leaven prohibition of later generations lasts all seven days. The first flag is the Passover of Egypt; the second the Passover of later generations. -/
namespace Talmud.YoseiHaGeliliOnPassoverInEgypt
open Catalog

def paragraph1 : List String := ["אלא", "אחמץ", "מכלל", "דפסח", "מצרים", "לילה", "אחד", "ותו", "לא", "והתניא", "רבי", "יוסי", "הגלילי", "אומר", "מנין", "לפסח", "מצרים", "שאין", "חימוצו", "נוהג", "אלא", "יום", "אחד", "ת\"ל", "(שמות", "יג,", "ג)", "לא", "יאכל", "חמץ", "וסמיך", "ליה", "היום", "אתם", "יוצאים"]
def paragraph2 : List String := ["אלא", "ה\"ק", "לילה", "אחד", "והוא", "הדין", "לפסח", "דורות", "וחימוצו", "כל", "היום", "ופסח", "דורות", "נוהג", "כל", "שבעה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev leavenDays (egypt : Bool) : Nat := if egypt then 1 else 7
abbrev eatenOneNight (egypt generations : Bool) : Bool := egypt || generations

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 10).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 14).take 9 = ["מנין", "לפסח", "מצרים", "שאין", "חימוצו", "נוהג", "אלא", "יום", "אחד"]) ∧
    (leavenDays true = 1 ∧ leavenDays false = 7 ∧ leavenDays true + 6 = leavenDays false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 46).take 4 = ["ופסח", "דורות", "נוהג", "כל"]) ∧
    (eatenOneNight true g = true ∧ eatenOneNight false true = true ∧ eatenOneNight false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.YoseiHaGeliliOnPassoverInEgypt
