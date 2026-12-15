import VerifiedTalmud.Catalog
/-! 8b:19–23. Consider only alternatives to the ordinary Hebrew text. Group tefillin and mezuzot together under the common restriction. Track sinew stitching and impurity of hands for qualifying texts. Rava announces a resolution of the subsequent challenge without giving it in this unit. -/
namespace Talmud.ScrollLanguagesAndSharedRequirements
open Catalog

def paragraph19 : List String := ["מתני׳", "אין", "בין", "ספרים", "לתפלין", "ומזוזות", "אלא", "שהספרים", "נכתבין", "בכל", "לשון", "ותפלין", "ומזוזות", "אינן", "נכתבות", "אלא", "אשורית"]
def paragraph20 : List String := ["רשב\"ג", "אומר", "אף", "בספרים", "לא", "התירו", "שיכתבו", "אלא", "יוונית:"]
def paragraph21 : List String := ["גמ׳", "הא", "לתופרן", "בגידין", "ולטמא", "את", "הידים", "זה", "וזה", "שוין:"]
def paragraph22 : List String := ["וספרים", "נכתבין", "בכל", "לשון", "וכו':", "ורמינהו", "מקרא", "שכתבו", "תרגום", "ותרגום", "שכתבו", "מקרא", "וכתב", "עברי", "אינו", "מטמא", "את", "הידים", "עד", "שיכתבנו", "בכתב", "אשורית", "על", "הספר", "ובדיו"]
def paragraph23 : List String := ["אמר", "רבא", "לא", "קשיא"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23
abbrev foreignAllowed (scroll gamliel greek : Bool) := scroll && (!gamliel || greek)
abbrev commonRules (_scroll : Bool) := (true,true)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 17).take 1 = ["רשב\"ג"]) else
  if p = «rava» then decide ((words.drop 62).take 1 = ["רבא"]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["שהספרים", "נכתבין", "בכל", "לשון"] ∧
     (words.drop 17).take 9 = ["רשב\"ג", "אומר", "אף", "בספרים", "לא", "התירו", "שיכתבו", "אלא", "יוונית:"]) ∧
    (foreignAllowed s false g ≠ foreignAllowed s true g ↔ s = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 9 = ["הא", "לתופרן", "בגידין", "ולטמא", "את", "הידים", "זה", "וזה", "שוין:"] ∧
     (words.drop 61).take 4 = ["אמר", "רבא", "לא", "קשיא"]) ∧
    (commonRules s = commonRules (!s) ∧ commonRules s = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ScrollLanguagesAndSharedRequirements
