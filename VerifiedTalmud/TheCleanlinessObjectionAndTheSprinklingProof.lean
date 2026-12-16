import VerifiedTalmud.Catalog
/-! 46b:2–4. The suggestion of mere cleanliness challenges the argument from laundering. The replacement uses the reported act of Moses and the premise that sprinkling presupposes immersion. Allow the case of laundering alone with no sprinkling. The received implication is then compatible with either immersion status. -/
namespace Talmud.TheCleanlinessObjectionAndTheSprinklingProof
open Catalog

def paragraph2 : List String := ["מנא", "ליה", "אילימא", "מדכתיב", "(שמות", "יט,", "י)", "לך", "אל", "העם", "וקדשתם", "היום", "ומחר", "וכבסו", "שמלותם", "ומה", "במקום", "שאין", "טעון", "כבוס", "טעון", "טבילה", "מקום", "שטעון", "כבוס", "אינו", "דין", "שטעון", "טבילה"]
def paragraph3 : List String := ["ודלמא", "נקיות", "בעלמא"]
def paragraph4 : List String := ["אלא", "מהכא", "(שמות", "כד,", "ח)", "ויקח", "משה", "את", "הדם", "ויזרוק", "על", "העם", "וגמירי", "דאין", "הזאה", "בלא", "טבילה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev witness111 (sprinkled immersed : Bool) := !sprinkled || immersed

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 38).take 1 = ["משה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 13).take 2 = ["וכבסו", "שמלותם"] ∧
     (words.drop 29).take 3 = ["ודלמא", "נקיות", "בעלמא"] ∧
     (words.drop 37).take 7 = ["ויקח", "משה", "את", "הדם", "ויזרוק", "על", "העם"] ∧
     (words.drop 45).take 4 = ["דאין", "הזאה", "בלא", "טבילה"]) ∧
    (witness111 true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 29).take 3 = ["ודלמא", "נקיות", "בעלמא"] ∧
     (words.drop 45).take 4 = ["דאין", "הזאה", "בלא", "טבילה"]) ∧
    (witness111 false i = true ∧ witness111 false (!i) = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheCleanlinessObjectionAndTheSprinklingProof
