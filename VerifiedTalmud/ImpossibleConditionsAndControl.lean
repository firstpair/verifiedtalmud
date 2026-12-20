import VerifiedTalmud.Catalog
/-! 84a:9, 84a:13, 84a:18. In the discussion of Rav Naḥman and Rav Yehuda, the reply distinguishes personal control from dependence on someone else’s decision. Ability to do one’s part does not by itself secure a later divorce. With the other requirements fixed, the initial view leaves an impossible condition unsatisfied. Rabbi Yehuda ben Teima discards it. These two models diverge exactly on conditions classed as impossible. The question contrasts Abaye and Rava. In Rava’s reply, even assuming the actor willing, one must consider cooperation for an act involving another person. The model tests this obstacle alone. -/
namespace Talmud.ImpossibleConditionsAndControl
open Catalog

def paragraph9 : List String := ["הכי", "השתא", "התם", "בדידיה", "קיימא", "דאי", "בעי", "מבריז", "נפשיה", "בסילואתא", "ולא", "נאים", "הכא", "בדידה", "קיימא", "לאיגרושי"]
def paragraph13 : List String := ["ת\"ר", "ה\"ז", "גיטך", "ע\"מ", "שתעלי", "לרקיע", "ע\"מ", "שתרדי", "לתהום", "ע\"מ", "שתבלעי", "קנה", "של", "ד'", "אמות", "ע\"מ", "שתביאי", "לי", "קנה", "בן", "ק'", "אמה", "ע\"מ", "שתעברי", "את", "הים", "הגדול", "ברגליך", "אינו", "גט"]
def paragraph18 : List String := ["מיתיבי", "הרי", "זה", "גיטך", "ע\"מ", "שתבעלי", "לפלוני", "נתקיים", "התנאי", "הרי", "זה", "גט", "ואם", "לאו", "אינו", "גט", "על", "מנת", "שלא", "תבעלי", "לאבא", "ולאביך", "אין", "חוששין", "שמא", "נבעלה", "להן"]
def context84ap8 : List String := ["ורב", "נחמן", "אמר", "יישן", "היום", "ואין", "חוששין", "שמא", "יישן", "למחר"]
def context84ap7 : List String := ["וכי", "תימא", "אפשר", "דמינסבא", "היום", "ומיגרשה", "למחר", "ומקיימא", "לתנאה", "ולהך", "דפליגת", "עליה", "דרב", "יהודה", "קמדמית", "ליה", "דאתמר", "קונם", "עיני", "בשינה", "היום", "אם", "אישן", "למחר", "אמר", "רב", "יהודה", "אל", "יישן", "היום", "שמא", "יישן", "למחר"]
def context84ap14 : List String := ["רבי", "יהודה", "בן", "תימא", "אומר", "כזה", "גט", "כלל", "אמר", "ר'", "יהודה", "בן", "תימא", "כל", "תנאי", "שאי", "אפשר", "לו", "לקיימו", "בסופו", "והתנה", "עליו", "מתחילתו", "אינו", "אלא", "כמפליגה", "בדברים", "וכשר"]
def context84ap20 : List String := ["אמר", "לך", "רבא", "בשלמא", "בשר", "חזיר", "אפשר", "דאכלה", "ולקיא", "פלוני", "נמי", "אפשר", "דמשחדא", "ביה", "בממונא", "אלא", "אבא", "ואביך", "בדידה", "קיימא", "נהי", "דאיהי", "עבדא", "איסורא", "אבא", "ואביך", "מי", "עבדי", "איסורא"]
def context84ap19 : List String := ["ואילו", "על", "מנת", "שתבעלי", "לאבא", "ולאביך", "לא", "קתני", "לאביי", "ניחא", "לרבא", "קשיא"]
def words : List String := paragraph9 ++ paragraph13 ++ paragraph18

def assured (canAct needsOther : Bool) := canAct && !needsOther
def operative (discardImpossible possible achieved : Bool) :=
  if possible then achieved else discardImpossible
def attainable (requiresAnother otherCooperates : Bool) := !requiresAnother || otherCooperates

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context84ap8.drop 0).take 2 = ["ורב", "נחמן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context84ap7.drop 24).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «yehudah-b-tema» then decide ((context84ap14.drop 1).take 3 = ["יהודה", "בן", "תימא"]) else
  if p = «rava» then decide ((context84ap20.drop 2).take 2 = ["רבא", "בשלמא"]) else
  if p = «abaye» then decide ((context84ap19.drop 8).take 1 = ["לאביי"]) else
  false

theorem control (able : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 3 = ["התם", "בדידיה", "קיימא"] ∧
     (words.drop 12).take 4 = ["הכא", "בדידה", "קיימא", "לאיגרושי"]) ∧
    (assured able false ≠ assured able true ↔ able = true) := by
  refine ⟨by decide, ?_⟩
  cases able <;> decide

theorem impossible (p a : Bool) :
    (inPassage «yehudah-b-tema» = true ∧
     (context84ap14.drop 13).take 6 = ["כל", "תנאי", "שאי", "אפשר", "לו", "לקיימו"] ∧
     (words.drop 19).take 3 = ["ע\"מ", "שתעלי", "לרקיע"] ∧
     (words.drop 38).take 8 = ["ע\"מ", "שתעברי", "את", "הים", "הגדול", "ברגליך", "אינו", "גט"]) ∧
    (operative true p a ≠ operative false p a ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem cooperation (other agrees : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context84ap19.drop 6).take 2 = ["לא", "קתני"] ∧
     (words.drop 53).take 9 = ["נתקיים", "התנאי", "הרי", "זה", "גט", "ואם", "לאו", "אינו", "גט"] ∧
     (words.drop 68).take 5 = ["אין", "חוששין", "שמא", "נבעלה", "להן"]) ∧
    (attainable other agrees = false ↔ other = true ∧ agrees = false) := by
  refine ⟨by decide, ?_⟩
  cases other <;> cases agrees <;> decide

end Talmud.ImpossibleConditionsAndControl
