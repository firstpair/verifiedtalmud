import VerifiedTalmud.Catalog
/-! 103b:11–14. The school of Rabbi Yannai identifies vine supports. Test the explanation by joint supply alone, without inferring a division ratio. Assume the water source has failed. Contrast Rav Pappa’s local channel with the regional disaster proposed in the objection. -/
namespace Talmud.VineSupportsAndTheLocalChannel
open Catalog

def paragraph11 : List String := ["כשם", "שחולקין", "ביין", "כך", "חולקין", "בזמורות", "ובקנים:", "קנים", "מאי", "עבידתייהו", "אמרי", "דבי", "רבי", "ינאי", "קנים", "המוחלקין", "שבהן", "מעמידין", "את", "הגפנים:"]
def paragraph12 : List String := ["ושניהם", "מספקין", "את", "הקנים:", "למה", "לי", "מה", "טעם", "קאמר", "מה", "טעם", "שניהם", "חולקין", "בקנים", "משום", "דשניהם", "מספקין", "את", "הקנים:"]
def paragraph13 : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "והיא", "בית", "השלחין", "או", "בית", "האילן", "יבש", "המעין", "ונקצץ", "האילן", "אינו", "מנכה", "לו", "מן", "חכורו", "אם", "אמר", "לו", "חכור", "לי", "שדה", "בית", "השלחין", "זו", "או", "שדה", "בית", "האילן", "זה", "יבש", "המעין", "ונקצץ", "האילן", "מנכה", "לו", "מן", "חכורו:"]
def paragraph14 : List String := ["גמ׳", "היכי", "דמי", "אילימא", "דיבש", "נהרא", "רבה", "אמאי", "אינו", "מנכה", "לו", "מן", "חכורו", "נימא", "ליה", "מכת", "מדינה", "היא", "אמר", "רב", "פפא", "דיבש", "נהרא", "זוטא", "דאמר", "ליה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev sharedReason (owner tenant : Bool) := owner && tenant
abbrev deduction (specified regional : Bool) := specified || regional

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 12).take 2 = ["רבי", "ינאי"]) else
  if p = «rav-pappa» then decide ((words.drop 99).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (o t : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 10).take 10 = ["אמרי", "דבי", "רבי", "ינאי", "קנים", "המוחלקין", "שבהן", "מעמידין", "את", "הגפנים:"] ∧
     (words.drop 34).take 5 = ["משום", "דשניהם", "מספקין", "את", "הקנים:"]) ∧
    (sharedReason o t = true ↔ o = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 49).take 6 = ["יבש", "המעין", "ונקצץ", "האילן", "אינו", "מנכה"] ∧
     (words.drop 95).take 3 = ["מכת", "מדינה", "היא"] ∧
     (words.drop 98).take 6 = ["אמר", "רב", "פפא", "דיבש", "נהרא", "זוטא"]) ∧
    (deduction true r ≠ deduction false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.VineSupportsAndTheLocalChannel
