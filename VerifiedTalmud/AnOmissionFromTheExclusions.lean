import VerifiedTalmud.Catalog
/-! 65a:16. In the objection to the distinction between Rabbi Akiva and the Rabbis, assume speech supplies no recognized act. The second omission is problematic when the same action requirement also excludes the medium. Ulla supplies an additional act and Rava adjusts its description to avoid reclassifying the case entirely. Test how recognizing an act separates the examples under the Rabbis’ requirement. -/
namespace Talmud.AnOmissionFromTheExclusions
open Catalog

def words : List String := ["אי", "הכי", "יצא", "מגדף", "ובעל", "אוב", "מיבעי", "ליה"]
def context65ap15 : List String := ["כי", "קאמר", "ר\"ל", "נמי", "לר\"ע", "אבל", "לרבנן", "לא"]
def context65ap17 : List String := ["אלא", "אמר", "עולא", "במקטר", "לשד"]
def context65ap18 : List String := ["א\"ל", "רבא", "מקטר", "לשד", "עובד", "עבודת", "כוכבים", "הוא", "אלא", "אמר", "רבא", "במקטר", "לחבר"]
def context65ap14 : List String := ["השתא", "לריש", "לקיש", "כפיפת", "קומתו", "לרבנן", "לא", "הוי", "מעשה", "הקשת", "זרועותיו", "דבעל", "אוב", "הוי", "מעשה"]


def excluded (requireAct recognizedAct : Bool) := requireAct && !recognizedAct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context65ap15.drop 2).take 2 = ["ר\"ל", "נמי"]) else
  if p = «rabbi-akiva» then decide ((context65ap15.drop 4).take 1 = ["לר\"ע"]) else
  if p = «ulla» then decide ((context65ap17.drop 1).take 2 = ["אמר", "עולא"]) else
  if p = «rava» then decide ((context65ap18.drop 9).take 2 = ["אמר", "רבא"]) else
  false

theorem listLength (r a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context65ap14.drop 9).take 6 = ["הקשת", "זרועותיו", "דבעל", "אוב", "הוי", "מעשה"] ∧
     (words.drop 2).take 6 = ["יצא", "מגדף", "ובעל", "אוב", "מיבעי", "ליה"]) ∧
    ((excluded r false && excluded r a) = true ↔ r = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem reclassification (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     (context65ap18.drop 11).take 2 = ["במקטר", "לחבר"] ∧
     (words.drop 0).take 4 = ["אי", "הכי", "יצא", "מגדף"]) ∧
    (excluded r false ≠ excluded r true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AnOmissionFromTheExclusions
