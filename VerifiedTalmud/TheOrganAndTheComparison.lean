import VerifiedTalmud.Catalog
/-! 13b:3, 13b:7, 13b:8. Rav Yehuda reads mouth, hands and feet as objects restricted with respect to particular acts. In this comparison an oath can reach the bare action as well. Distinguish restrictions already imposed by law from status made by a vow. Keep the object tangible and the formula a vow. Follow Abaye’s distinction between legal effect and requiring a petition lest the speaker become careless. The procedural result can differ from the substantive result. -/
namespace Talmud.TheOrganAndTheComparison
open Catalog

def paragraph3 : List String := ["מתני׳", "האומר", "לחבירו", "קונם", "פי", "מדבר", "עמך", "ידי", "עושה", "עמך", "רגלי", "מהלכת", "עמך", "אסור"]
def paragraph7 : List String := ["מתני׳", "ואלו", "מותרין", "חולין", "שאוכל", "לך", "כבשר", "חזיר", "כעבודה", "זרה", "כעורות", "לבובין", "כנבילות", "וטריפות", "כשקצים", "ורמשים", "כחלת", "אהרן", "וכתרומתו", "מותר"]
def paragraph8 : List String := ["האומר", "לאשתו", "הרי", "את", "עלי", "כאימא", "פותחין", "לו", "פתח", "ממקום", "אחר", "שלא", "יקל", "ראשו", "לכך"]
def context13bp5 : List String := ["אמר", "רב", "יהודה", "באומר", "ייאסר", "פי", "לדיבורי", "ידיי", "למעשיהם", "רגליי", "להילוכן", "דייקא", "נמי", "דקתני", "פי", "מדבר", "עמך", "ולא", "קתני", "שאני", "מדבר", "עמך"]
def context13bp4 : List String := ["גמ׳", "ורמינהו", "חומר", "בשבועות", "מבנדרים", "ובנדרים", "מבשבועות", "חומר", "בנדרים", "שהנדרים", "חלין", "על", "המצווה", "כברשות", "מה", "שאין", "כן", "בשבועות", "וחומר", "בשבועות", "שהשבועות", "חלות", "על", "דבר", "שיש", "בו", "ממש", "ושאין", "בו", "ממש", "מה", "שאין", "כן", "בנדרים"]
def context14ap5 : List String := ["מנא", "הני", "מילי", "אמר", "קרא", "איש", "כי", "ידור", "נדר", "לה'", "עד", "שידור", "בדבר", "הנדור"]
def context14ap8 : List String := ["אמר", "אביי", "לא", "אמר", "כלום", "מדאורייתא", "וצריך", "שאלה", "מדרבנן", "רבא", "אמר", "הא", "בתלמידי", "חכמים", "הא", "בעם", "הארץ"]
def words : List String := paragraph3 ++ paragraph7 ++ paragraph8

def binding (oath tangible analogous designated : Bool) := oath || (tangible && (!analogous || designated))
def review (bindingVow concern : Bool) := bindingVow || concern

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context13bp5.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «aaron» then decide ((words.drop 30).take 2 = ["כחלת", "אהרן"]) else
  false

theorem organ (o d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context13bp4.drop 20).take 10 = ["שהשבועות", "חלות", "על", "דבר", "שיש", "בו", "ממש", "ושאין", "בו", "ממש"] ∧
     (words.drop 3).take 10 = ["קונם", "פי", "מדבר", "עמך", "ידי", "עושה", "עמך", "רגלי", "מהלכת", "עמך"]) ∧
    (binding o true false d ≠ binding o false false d ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

theorem portion (a d : Bool) :
    (inPassage «aaron» = true ∧
     (context14ap5.drop 10).take 4 = ["עד", "שידור", "בדבר", "הנדור"] ∧
     (words.drop 30).take 4 = ["כחלת", "אהרן", "וכתרומתו", "מותר"]) ∧
    (binding false true a d = false ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem petition (v c : Bool) :
    ((context14ap8.drop 0).take 9 = ["אמר", "אביי", "לא", "אמר", "כלום", "מדאורייתא", "וצריך", "שאלה", "מדרבנן"] ∧
     (words.drop 40).take 9 = ["פותחין", "לו", "פתח", "ממקום", "אחר", "שלא", "יקל", "ראשו", "לכך"]) ∧
    (review v c ≠ v ↔ v = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases c <;> decide

end Talmud.TheOrganAndTheComparison
