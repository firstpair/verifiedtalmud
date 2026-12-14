import VerifiedTalmud.Catalog
/-! 29b:17–18. Three may not read one volume together; by implication two may. The number is the readers; the flag that they read the same topic. Two may read together on one topic; on two topics they may not. -/
namespace Talmud.TwoReadersInOneScroll
open Catalog

def paragraph17 : List String := ["אבל", "לא", "ילמוד", "בו", "בתחלה", "ולא", "יקרא", "אחר", "עמו:", "ורמינהו", "לא", "יקרא", "פרשה", "וישנה", "ולא", "יקרא", "בו", "פרשה", "ויתרגם", "ולא", "יפתח", "בו", "יותר", "מג'", "דפין", "ולא", "יקראו", "בו", "שלשה", "בני", "אדם", "בכרך", "אחד", "הא", "שנים", "קורין"]
def paragraph18 : List String := ["אמר", "אביי", "לא", "קשיא", "כאן", "בענין", "אחד", "כאן", "בשני", "ענינים:"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayRead (readers : Nat) (sameTopic : Bool) : Bool := decide (readers < 3) && sameTopic

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 36).take 4 = ["אמר", "אביי", "לא", "קשיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 8 = ["ולא", "יקראו", "בו", "שלשה", "בני", "אדם", "בכרך", "אחד"]) ∧
    (mayRead 3 s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 38).take 5 = ["לא", "קשיא", "כאן", "בענין", "אחד"]) ∧
    (mayRead 2 s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoReadersInOneScroll
