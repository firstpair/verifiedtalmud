import VerifiedTalmud.Catalog
/-! 5a:5–6. Identify loss of value with damage. Pain and humiliation have their own existing entries. None represents the penalty outside the scope of the list. Enumerate the possible images of the classification. -/
namespace Talmud.RestitutionAlreadyCounted
open Catalog

def paragraph5 : List String := ["האונס", "והמפתה", "והמוציא", "שם", "רע", "דממונא", "הוא", "ליתני"]
def paragraph6 : List String := ["מה", "נפשך", "אי", "נזק", "תנא", "ליה", "אי", "צער", "תנא", "ליה", "אי", "בשת", "תנא", "ליה", "אי", "פגם", "היינו", "נזק", "מה", "אית", "לך", "למימר", "קנסא", "בקנסא", "לא", "קמיירי"]

def words : List String := paragraph5 ++ paragraph6
inductive Claim where | damage | pain | shame | diminution | fine deriving DecidableEq
abbrev classify : Claim → Option Claim
  | .fine => none
  | .diminution => some .damage
  | x => some x

theorem textualCase (c : Claim) :
    ((words.drop 10).take 16 = ["אי", "נזק", "תנא", "ליה", "אי", "צער", "תנא", "ליה", "אי", "בשת", "תנא", "ליה", "אי", "פגם", "היינו", "נזק"]) ∧
    (classify c = some .damage ↔ c = .damage ∨ c = .diminution) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Claim) :
    ((words.drop 26).take 8 = ["מה", "אית", "לך", "למימר", "קנסא", "בקנסא", "לא", "קמיירי"]) ∧
    (classify c ∈ [some .damage, some .pain, some .shame, none] ∧ (classify c = none ↔ c = .fine)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RestitutionAlreadyCounted
