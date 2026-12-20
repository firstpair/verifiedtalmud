import VerifiedTalmud.Catalog
/-! 62b:1, 62b:9. Corners, a gamma and alternating neighbors each admit competing readings. For the question of including the full plot, record a definite answer only when both readings agree. For Rava’s distinct case of three specified sides, let value mean a row of palms or nine kav of sowing area. The two versions diverge for enclosed valuable land and for unenclosed land without that value. -/
namespace Talmud.AlternatingAndOmittedBoundaries
open Catalog

def paragraph1 : List String := ["בסירוגין", "מהו", "תיקו"]
def paragraph9 : List String := ["מבלע", "ואיכא", "עליה", "לא", "מבלע", "וליכא", "עליה", "אתמר", "לה", "להאי", "גיסא", "ואתמר", "לה", "להאי", "גיסא", "שודא", "דדייני:"]
def context62ap6 : List String := ["איבעיא", "להו", "סיים", "לו", "את", "הקרנות", "מהו", "כמין", "גאם", "מהו"]
def context62bp4 : List String := ["אמר", "רבא", "הלכתא", "קנה", "הכל", "חוץ", "ממצר", "רביעי", "ולא", "אמרן", "אלא", "דלא", "מבלע", "אבל", "מבלע", "קנה"]
def context62bp6 : List String := ["איכא", "דאמרי", "אמר", "רבא", "הלכתא", "קנה", "הכל", "ואפילו", "מצר", "רביעי", "ולא", "אמרן", "אלא", "דמבלע", "אבל", "לא", "מבלע", "לא", "קני"]
def words : List String := paragraph1 ++ paragraph9

def recorded (a b : Bool) : Option Bool := if a == b then some a else none
def generous (inside valuable : Bool) := inside || !valuable
def narrow (inside valuable : Bool) := inside && !valuable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context62bp4.drop 0).take 3 = ["אמר", "רבא", "הלכתא"]) else
  false

theorem openQuestion (a : Bool) :
    ((context62ap6.drop 2).take 8 = ["סיים", "לו", "את", "הקרנות", "מהו", "כמין", "גאם", "מהו"] ∧
     (words.drop 0).take 3 = ["בסירוגין", "מהו", "תיקו"]) ∧
    (recorded a (!a) = none ∧ recorded a a = some a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem twoVersions (inside value : Bool) :
    (inPassage «rava» = true ∧
     (context62bp6.drop 0).take 5 = ["איכא", "דאמרי", "אמר", "רבא", "הלכתא"] ∧
     (words.drop 3).take 7 = ["מבלע", "ואיכא", "עליה", "לא", "מבלע", "וליכא", "עליה"] ∧
     (words.drop 18).take 2 = ["שודא", "דדייני:"]) ∧
    ((recorded (generous inside value) (narrow inside value) = none ↔ inside = value)) := by
  refine ⟨by decide, ?_⟩
  cases inside <;> cases value <;> decide

end Talmud.AlternatingAndOmittedBoundaries
