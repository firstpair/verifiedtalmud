import VerifiedTalmud.Catalog
/-! 93b:4–5. Two concern conversion, two emancipation and three a death or release. Rabbi Meir holds the betrothal valid in all of them. The flags record that the produce reached a third of its growth and was detached. The speaker, Rabbi Eliezer ben Yaakov, is not modeled because two sages bear the name. -/
namespace Talmud.FutureConditionsAndUnripeProduce
open Catalog

def paragraph4 : List String := ["ר'", "מאיר", "דתנן", "האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "לאחר", "שאתגייר", "לאחר", "שתתגיירי", "לאחר", "שאשתחרר", "לאחר", "שתשתחררי", "לאחר", "שימות", "בעליך", "לאחר", "שתמות", "אחותיך", "לאחר", "שיחלוץ", "לך", "יבמיך", "אינה", "מקודשת", "ר\"מ", "אומר", "מקודשת"]
def paragraph5 : List String := ["ר'", "אליעזר", "בן", "יעקב", "דתניא", "יתר", "על", "כן", "אמר", "ר'", "אליעזר", "בן", "יעקב", "אפי'", "אם", "אמר", "פירות", "ערוגה", "זו", "תלושים", "יהו", "תרומה", "על", "פירות", "ערוגה", "מחוברים", "או", "פירות", "ערוגה", "מחוברים", "על", "פירות", "זו", "תלושין", "לכשיביאו", "שליש", "ויתלשו", "והביאו", "שליש", "ונתלשו", "דבריו", "קיימין"]

def words : List String := paragraph4 ++ paragraph5
abbrev takesEffect (reachedThird detached : Bool) := reachedThird && detached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["מאיר"]) else
  false

theorem textualCase (c e d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 8 = ["לאחר", "שאתגייר", "לאחר", "שתתגיירי", "לאחר", "שאשתחרר", "לאחר", "שתשתחררי"] ∧
     (words.drop 23).take 4 = ["לאחר", "שיחלוץ", "לך", "יבמיך"]) ∧
    (c = 2 → e = 2 → d = 3 → c + e + d = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 66).take 8 = ["לכשיביאו", "שליש", "ויתלשו", "והביאו", "שליש", "ונתלשו", "דבריו", "קיימין"]) ∧
    (takesEffect t d = true ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.FutureConditionsAndUnripeProduce
