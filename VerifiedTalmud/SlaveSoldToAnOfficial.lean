import VerifiedTalmud.Catalog
/-! 44a:5–6. He goes free, as if sold to any gentile. Flags: sold to the official; the master could have appeased him. He should have appeased the official and did not; the penalty rests on that. -/
namespace Talmud.SlaveSoldToAnOfficial
open Catalog

def paragraph5 : List String := ["תא", "שמע", "דאמר", "רב", "המוכר", "עבדו", "לפרהנג", "עובד", "כוכבים", "יצא", "לחירות", "התם", "הוה", "ליה", "לפייס", "ולא", "פייס"]
def paragraph6 : List String := ["גופא", "אמר", "רב", "המוכר", "עבדו", "לפרהנג", "עובד", "כוכבים", "יצא", "לחירות", "מאי", "הוה", "ליה", "למעבד", "הוה", "ליה", "לפייס", "ולא", "פייס"]

def words : List String := paragraph5 ++ paragraph6
abbrev freed (soldToOfficial couldAppease : Bool) := soldToOfficial && couldAppease

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["דאמר", "רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 9 = ["דאמר", "רב", "המוכר", "עבדו", "לפרהנג", "עובד", "כוכבים", "יצא", "לחירות"]) ∧
    (freed s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 27).take 9 = ["מאי", "הוה", "ליה", "למעבד", "הוה", "ליה", "לפייס", "ולא", "פייס"]) ∧
    (freed true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SlaveSoldToAnOfficial
