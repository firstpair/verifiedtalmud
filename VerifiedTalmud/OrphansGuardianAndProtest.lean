import VerifiedTalmud.Catalog
/-! 67b:1–2. The second flag marks the remedy, which follows the ruling Rav Naḥman cites from Shmuel. The record stores the view cited from Shmuel and Rav Naḥman’s own view. -/
namespace Talmud.OrphansGuardianAndProtest
open Catalog

def paragraph1 : List String := ["אין", "חוששין", "למיעוטא", "ואיבעית", "אימא", "לעולם", "קסבר", "חוששין", "למיעוטא", "דעבדינן", "ליה", "תקנתא", "כרב", "נחמן", "אמר", "שמואל"]
def paragraph2 : List String := ["דאמר", "רב", "נחמן", "אמר", "שמואל", "יתומים", "שבאו", "לחלוק", "בנכסי", "אביהם", "ב\"ד", "מעמידין", "להם", "אפוטרופוס", "ובורר", "להם", "חלק", "יפה", "הגדילו", "יכולין", "למחות", "ורב", "נחמן", "דידיה", "אומר", "הגדילו", "אין", "יכולין", "למחות", "דא\"כ", "מה", "כח", "ב\"ד", "יפה"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayEat (concernForMinority remedy : Bool) := !concernForMinority || remedy
abbrev protest (p : Person) : Option Bool := if p = «shmuel-(amora)» then some true else if p = «rav-nachman-b-yaakov» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 1 = ["נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 1 = ["שמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["חוששין", "למיעוטא", "דעבדינן", "ליה", "תקנתא"]) ∧
    (mayEat true r = r ∧ mayEat false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 11 = ["הגדילו", "יכולין", "למחות", "ורב", "נחמן", "דידיה", "אומר", "הגדילו", "אין", "יכולין", "למחות"]) ∧
    (protest «shmuel-(amora)» = some true ∧ protest «rav-nachman-b-yaakov» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrphansGuardianAndProtest
