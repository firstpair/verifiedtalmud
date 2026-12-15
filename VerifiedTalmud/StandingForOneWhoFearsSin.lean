import VerifiedTalmud.Catalog
/-! 31b:1–2. The first flag marks the inner keys (Torah), the second the outer keys (fear of Heaven). One given only the inner keys cannot get in; both are needed. The first flag marks that he fears sin, the second that he is learned. One of them says to rise because he fears sin, the other because he is learned; either reason suffices to rise, and the model rises for neither when both are absent. Rabbi Elazar here, the colleague of Rabbi Simon, is taken to be Rabbi Elazar ben Pedat. -/
namespace Talmud.StandingForOneWhoFearsSin
open Catalog

def paragraph1 : List String := ["יראת", "שמים", "דומה", "לגזבר", "שמסרו", "לו", "מפתחות", "הפנימיות", "ומפתחות", "החיצונות", "לא", "מסרו", "לו", "בהי", "עייל", "מכריז", "רבי", "ינאי", "חבל", "על", "דלית", "ליה", "דרתא", "ותרעא", "לדרתא", "עביד", "אמר", "רב", "יהודה", "לא", "ברא", "הקב\"ה", "את", "עולמו", "אלא", "כדי", "שייראו", "מלפניו", "שנאמר", "(קהלת", "ג,", "יד)", "והאלהים", "עשה", "שייראו", "מלפניו"]
def paragraph2 : List String := ["ר'", "סימון", "ור'", "אלעזר", "הוו", "יתבי", "חליף", "ואזיל", "ר'", "יעקב", "בר", "אחא", "א\"ל", "חד", "לחבריה", "ניקו", "מקמיה", "דגבר", "דחיל", "חטאין", "הוא", "א\"ל", "אידך", "ניקו", "מקמיה", "דגבר", "בר", "אוריין", "הוא", "א\"ל", "אמינא", "לך", "אנא", "דגבר", "דחיל", "חטאין", "הוא", "ואמרת", "לי", "את", "בר", "אוריין", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev canEnter (innerKeys outerKeys : Bool) := innerKeys && outerKeys
abbrev standBefore (fearsSin learned : Bool) := fearsSin || learned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 16).take 2 = ["רבי", "ינאי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-simon» then decide ((words.drop 47).take 1 = ["סימון"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 48).take 2 = ["ור'", "אלעזר"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 55).take 3 = ["יעקב", "בר", "אחא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 4).take 9 = ["שמסרו", "לו", "מפתחות", "הפנימיות", "ומפתחות", "החיצונות", "לא", "מסרו", "לו"]) ∧
    (canEnter true false = false ∧ canEnter true true = true ∧ canEnter false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (l f : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 61).take 6 = ["ניקו", "מקמיה", "דגבר", "דחיל", "חטאין", "הוא"]) ∧
    (standBefore true l = true ∧ standBefore f true = true ∧ standBefore false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

end Talmud.StandingForOneWhoFearsSin
