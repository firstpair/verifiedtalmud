import VerifiedTalmud.Catalog
/-! 3b:1–2, 3b:3–4, 3b:10, 3b:12. The suggested explanation has the debtor delay payment until funds arrive. Rabbi Ḥiyya’s inference is needed for evidence by witnesses because their testimony alone need not establish that explanation. An admission can bind for an ordinary debt. The proposed correction reads the monetary comparison as referring to fines under otherwise sufficient evidence. Rabbi Ḥiyya is taken to follow Rabbi Meir about witnesses obligating an offering. Classifying the guilt-offering as an offering makes the same answer available here. Track the two stated challenges to testimony, contradiction of the account and refutation of the witnesses’ presence. This objection motivates changing the proposed comparison to one witness. -/
namespace Talmud.HowFarWitnessesCanBeCompared
open Catalog

def paragraph1 : List String := ["והאי", "בכוליה", "בעי", "דלודי", "ליה", "והאי", "דלא", "אודי", "אשתמוטי", "הוא", "דקא", "מישתמט", "מיניה", "סבר", "עד", "דהוו", "לי", "זוזי", "ופרענא", "ליה", "ואמר", "רחמנא", "רמי", "שבועה", "עליה", "כי", "היכי", "דלודי", "ליה", "בכוליה"]
def paragraph2 : List String := ["אבל", "העדאת", "עדים", "דליכא", "למימר", "הכי", "אימא", "לא", "קמ\"ל", "ק\"ו"]
def paragraph3 : List String := ["ומאי", "ק\"ו", "ומה", "פיו", "שאין", "מחייבו", "ממון", "מחייבו", "שבועה", "עדים", "שמחייבין", "אותו", "ממון", "אינו", "דין", "שמחייבין", "אותו", "שבועה"]
def paragraph4 : List String := ["ופיו", "אין", "מחייבו", "ממון", "והא", "הודאת", "בעל", "דין", "כמאה", "עדים", "דמי"]
def paragraph10 : List String := ["אלא", "מה", "לפיו", "שכן", "מחייבו", "אשם", "אשם", "היינו", "קרבן"]
def paragraph12 : List String := ["אלא", "מה", "לפיו", "שכן", "אינו", "בהכחשה", "ובהזמה", "תאמר", "בעדים", "שישנן", "בהכחשה", "ובהזמה"]
def context3ap18 : List String := ["דאמר", "רבה", "מפני", "מה", "אמרה", "תורה", "מודה", "מקצת", "הטענה", "ישבע", "חזקה", "אין", "אדם", "מעיז", "פניו", "בפני", "בע\"ח", "והאי", "בכוליה", "בעי", "דנכפריה", "והא", "דלא", "כפריה", "משום", "דאין", "אדם", "מעיז", "פניו"]
def context3bp11 : List String := ["אלא", "מה", "לפיו", "שכן", "מחייבו", "חומש", "הא", "לא", "קשיא", "רבי", "חייא", "כרבי", "מאיר", "סבירא", "ליה", "כי", "היכי", "דמחייב", "ליה", "קרבן", "מק\"ו", "מחייב", "ליה", "חומש", "מקל", "וחומר"]
def context3bp9 : List String := ["אמר", "רבי", "מאיר", "אם", "הביאוהו", "שנים", "לידי", "מיתה", "חמורה", "לא", "יביאוהו", "לידי", "קרבן", "הקל", "אמרו", "לו", "מה", "אם", "ירצה", "לומר", "מזיד", "הייתי", "יפטר"]
def context3bp5 : List String := ["מאי", "ממון", "קנס", "ומה", "פיו", "שאין", "מחייבו", "קנס", "מחייבו", "שבועה", "עדים", "שמחייבין", "אותו", "קנס", "אינו", "דין", "שמחייבין", "אותו", "שבועה"]
def context3bp13 : List String := ["אלא", "אתיא", "מעד", "אחד", "ומה", "עד", "אחד", "שאין", "מחייבו", "ממון", "מחייבו", "שבועה", "עדים", "שמחייבין", "אותו", "ממון", "אינו", "דין", "שמחייבין", "אותו", "שבועה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph10 ++ paragraph12

def delayed (presentCash intendsPayment : Bool) := !presentCash && intendsPayment
def canCharge (witnesses fine : Bool) := witnesses || !fine
def offeringGap (acceptMeir guilt : Bool) := !acceptMeir && guilt
def challengeable (testimony contradicted alibi : Bool) := testimony && (contradicted || alibi)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context3ap18.drop 0).take 2 = ["דאמר", "רבה"]) else
  if p = «rabbi-chiyya» then decide ((context3bp11.drop 9).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-meir» then decide ((context3bp9.drop 0).take 3 = ["אמר", "רבי", "מאיר"]) else
  false

theorem delay (cash intend : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 14).take 6 = ["עד", "דהוו", "לי", "זוזי", "ופרענא", "ליה"] ∧
     (words.drop 30).take 8 = ["אבל", "העדאת", "עדים", "דליכא", "למימר", "הכי", "אימא", "לא"]) ∧
    ((delayed cash intend = true ↔ cash = false ∧ intend = true) ∧ delayed true intend = delayed cash false) := by
  refine ⟨by decide, ?_⟩
  cases cash <;> cases intend <;> decide

theorem fine (fine : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (context3bp5.drop 0).take 3 = ["מאי", "ממון", "קנס"] ∧
     (words.drop 42).take 5 = ["ומה", "פיו", "שאין", "מחייבו", "ממון"] ∧
     (words.drop 62).take 7 = ["והא", "הודאת", "בעל", "דין", "כמאה", "עדים", "דמי"]) ∧
    (canCharge true fine ≠ canCharge false fine ↔ fine = true) := by
  refine ⟨by decide, ?_⟩
  cases fine <;> decide

theorem sacrifice (guilt : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 72).take 6 = ["שכן", "מחייבו", "אשם", "אשם", "היינו", "קרבן"]) ∧
    (offeringGap true guilt = false ∧ (offeringGap false guilt ≠ offeringGap true guilt ↔ guilt = true)) := by
  refine ⟨by decide, ?_⟩
  cases guilt <;> decide

theorem challenge (contradiction refuted : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (context3bp13.drop 0).take 4 = ["אלא", "אתיא", "מעד", "אחד"] ∧
     (words.drop 81).take 9 = ["שכן", "אינו", "בהכחשה", "ובהזמה", "תאמר", "בעדים", "שישנן", "בהכחשה", "ובהזמה"]) ∧
    (challengeable true contradiction refuted ≠ challengeable false contradiction refuted ↔ contradiction = true ∨ refuted = true) := by
  refine ⟨by decide, ?_⟩
  cases contradiction <;> cases refuted <;> decide

end Talmud.HowFarWitnessesCanBeCompared
