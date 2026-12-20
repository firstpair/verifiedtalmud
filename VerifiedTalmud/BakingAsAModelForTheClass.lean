import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55b:6, 55b:7, 55b:8, 55b:17. The two coordinates represent protecting the priests’ share and isolating baking as a model. Follow the answer that putting their share first would leave only the first use explicit. Assume baking occurred. Grouping all other acts as one agrees with separate liability for at most one other act. The difference begins at two. The suggested general-and-specific reading would retain only baking. The next paragraph rejects that treatment of these separated phrases. Compare them for any number of additional qualifying acts. The first attempt concerns Naḥshon’s goat. Rabbi Yehuda includes it for laying hands. Test a proposed extension to slaughter location against excluding it there. The continuation replaces the proposed exclusion with one about the slaughterer’s position. -/
namespace Talmud.BakingAsAModelForTheClass
open Catalog

def paragraph6 : List String := ["אם", "כן", "לכתוב", "חלקם", "לא", "תאפה", "חמץ", "מאי", "לא", "תאפה", "חמץ", "חלקם", "שמעת", "מינה", "תרתי"]
def paragraph7 : List String := ["ואימא", "אפייה", "דפרט", "בה", "רחמנא", "ליחייב", "חדא", "אינך", "ליחייב", "חדא", "אכולהו", "משום", "דהוה", "דבר", "שהיה", "בכלל", "ויצא", "מן", "הכלל", "ללמד", "לא", "ללמד", "על", "עצמו", "יצא", "אלא", "ללמד", "על", "הכלל", "כולו", "יצא"]
def paragraph8 : List String := ["ואימא", "לא", "תעשה", "כלל", "לא", "תאפה", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "אפייה", "אין", "מידי", "אחרינא", "לא"]
def paragraph17 : List String := ["והשתא", "דנפקא", "ליה", "מושחט", "את", "החטאת", "אותו", "למעוטי", "מאי", "למעוטי", "(נחשו\"ן", "ושח\"ט", "עו\"פ", "בפס\"ח", "סימן)"]
def context55bp9 : List String := ["אמר", "רבי", "אפטוריקי", "משום", "דהוי", "כלל", "ופרט", "המרוחקין", "זה", "מזה", "וכל", "כלל", "ופרט", "המרוחקין", "זה", "מזה", "אין", "דנין", "אותן", "בכלל", "ופרט"]
def context55bp18 : List String := ["אותו", "בצפון", "ואין", "שעיר", "נחשון", "בצפון"]
def context55bp20 : List String := ["וסמיכה", "גופה", "מנלן", "דתניא", "(ויקרא", "ד,", "כד)", "וסמך", "ידו", "על", "ראש", "השעיר", "לרבות", "שעיר", "נחשון", "לסמיכה", "דברי", "רבי", "יהודה", "ר\"ש", "אומר"]
def context55bp2 : List String := ["אפייה", "בכלל", "היתה", "למה", "יצאת", "להקיש", "אליה", "מה", "אפייה", "מיוחדת", "שהיא", "מעשה", "יחידי", "וחייבין", "עליה", "בפני", "עצמה", "אף", "אני", "אביא", "לישת'", "ועריכתה"]
def context55bp19 : List String := ["סד\"א", "הואיל", "ואיתרבי", "לענין", "סמיכה", "ליתרבי", "נמי", "לענין", "צפון", "קמ\"ל"]
def context56ap5 : List String := ["אלא", "אותו", "טעון", "צפון", "ואין", "השוחט", "עומד", "בצפון"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph17

def tasks (portionFirst : Bool) := (true,!portionFirst)
def count (other : Nat) := 1 + other
def grouped (other : Nat) := 1 + min 1 other
def specificOnly (nearby : Bool) (other : Nat) := if nearby then 1 else count other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-apturiki» then decide ((context55bp9.drop 0).take 3 = ["אמר", "רבי", "אפטוריקי"]) else
  if p = «nachshon-ben-aminadav» then decide ((context55bp18.drop 3).take 2 = ["שעיר", "נחשון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context55bp20.drop 16).take 3 = ["דברי", "רבי", "יהודה"]) else
  false

theorem wordOrder (f : Bool) :
    ((context55bp2.drop 7).take 6 = ["מה", "אפייה", "מיוחדת", "שהיא", "מעשה", "יחידי"] ∧
     (words.drop 2).take 5 = ["לכתוב", "חלקם", "לא", "תאפה", "חמץ"] ∧
     (words.drop 8).take 7 = ["לא", "תאפה", "חמץ", "חלקם", "שמעת", "מינה", "תרתי"]) ∧
    ((tasks f).1 = true ∧ ((tasks f).2 = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem everyAct (n : Nat) :
    ((context55bp2.drop 7).take 6 = ["מה", "אפייה", "מיוחדת", "שהיא", "מעשה", "יחידי"] ∧
     (words.drop 22).take 4 = ["אינך", "ליחייב", "חדא", "אכולהו"] ∧
     (words.drop 41).take 5 = ["ללמד", "על", "הכלל", "כולו", "יצא"]) ∧
    (count n ≠ grouped n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold count grouped
  omega

theorem distance (n : Nat) :
    (inPassage «rabbi-apturiki» = true ∧
     (words.drop 47).take 6 = ["לא", "תעשה", "כלל", "לא", "תאפה", "פרט"] ∧
     (words.drop 60).take 5 = ["אפייה", "אין", "מידי", "אחרינא", "לא"]) ∧
    (specificOnly true n < specificOnly false n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [specificOnly,count] <;> omega

theorem newQuestion (hands : Bool) :
    (inPassage «nachshon-ben-aminadav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context55bp19.drop 1).take 8 = ["הואיל", "ואיתרבי", "לענין", "סמיכה", "ליתרבי", "נמי", "לענין", "צפון"] ∧
     (context56ap5.drop 1).take 7 = ["אותו", "טעון", "צפון", "ואין", "השוחט", "עומד", "בצפון"] ∧
     (words.drop 71).take 3 = ["אותו", "למעוטי", "מאי"] ∧
     (words.drop 75).take 5 = ["(נחשו\"ן", "ושח\"ט", "עו\"פ", "בפס\"ח", "סימן)"]) ∧
    ((hands && true) ≠ (hands && false) ↔ hands = true) := by
  refine ⟨by decide, ?_⟩
  cases hands <;> decide

end Talmud.BakingAsAModelForTheClass
