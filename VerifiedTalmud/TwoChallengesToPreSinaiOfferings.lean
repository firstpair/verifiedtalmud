import VerifiedTalmud.Catalog
/-! 116a:18–19. Take the reply’s reading of the zevaḥim as food. Only the burnt offerings are designated for sacrifice in this reading. Adopt the chronology proposed in this answer alone. A sacrificial purpose cannot establish an earlier practice if the event was later. -/
namespace Talmud.TwoChallengesToPreSinaiOfferings
open Catalog

def paragraph18 : List String := ["והא", "כתיב", "(שמות", "י,", "כה)", "ויאמר", "משה", "גם", "אתה", "תתן", "בידינו", "זבחים", "ועולות", "ועשינו", "לה'", "אלהינו", "זבחים", "לאכילה", "ועולות", "להקרבה"]
def paragraph19 : List String := ["והא", "כתיב", "(שמות", "יח,", "יב)", "ויקח", "יתרו", "[חותן", "משה]", "עולה", "וזבחים", "ההוא", "לאחר", "מתן", "תורה", "הוא", "דכתיב"]

def words : List String := paragraph18 ++ paragraph19
abbrev earlierSacrifice (beforeSinai sacrificial : Bool) := beforeSinai && sacrificial

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 6).take 1 = ["משה"]) else
  if p = «yitro» then decide ((words.drop 26).take 1 = ["יתרו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «moses» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 5).take 8 = ["ויאמר", "משה", "גם", "אתה", "תתן", "בידינו", "זבחים", "ועולות"] ∧
     (words.drop 16).take 4 = ["זבחים", "לאכילה", "ועולות", "להקרבה"]) ∧
    (earlierSacrifice b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «moses» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 25).take 2 = ["ויקח", "יתרו"] ∧
     (words.drop 31).take 6 = ["ההוא", "לאחר", "מתן", "תורה", "הוא", "דכתיב"]) ∧
    (earlierSacrifice false s = false ∧ earlierSacrifice true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoChallengesToPreSinaiOfferings
