import VerifiedTalmud.Catalog
/-! 119a:7–8. A true flag marks merit or liability of another party that occasioned the section. Moses knew the liability to death. The case is settled in this model only when the mode is known too. -/
namespace Talmud.InheritanceSectionMerit
open Catalog

def paragraph7 : List String := ["וראויה", "היתה", "פרשת", "נחלות", "ליכתב", "על", "ידי", "משה", "אלא", "שזכו", "בנות", "צלפחד", "ונכתבה", "על", "ידן"]
def paragraph8 : List String := ["ויודע", "היה", "משה", "רבינו", "שהמקושש", "במיתה", "שנאמר", "(שמות", "לא,", "יד)", "מחלליה", "מות", "יומת", "אבל", "לא", "היה", "יודע", "באי", "זו", "מיתה", "הוא", "ימות", "וראויה", "היתה", "פרשת", "מקושש", "שתכתב", "ע\"י", "משה", "אלא", "שנתחייב", "מקושש", "ונכתבה", "על", "ידו", "ללמדך"]

def words : List String := paragraph7 ++ paragraph8
abbrev throughMoses (othersMerit : Bool) := !othersMerit
abbrev settled (knowsDeath knowsMode : Bool) := knowsDeath && knowsMode

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 1 = ["משה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 0).take 8 = ["וראויה", "היתה", "פרשת", "נחלות", "ליכתב", "על", "ידי", "משה"] ∧
     (words.drop 9).take 6 = ["שזכו", "בנות", "צלפחד", "ונכתבה", "על", "ידן"]) ∧
    (throughMoses m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (k : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 28).take 9 = ["אבל", "לא", "היה", "יודע", "באי", "זו", "מיתה", "הוא", "ימות"]) ∧
    (settled true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.InheritanceSectionMerit
