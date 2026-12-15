import VerifiedTalmud.Catalog
/-! 29a:22–23. The first flag marks a bird; the others mark cutting the majority of the first and of the second siman. A bird needs the majority of one siman, an animal the majority of both. Reish Lakish (written רשב״ל) asks why the clause is needed after “the majority of one is like all of it”. The flags mark that the High Priest cut the majority of the simanim and that the other priest completed the cut. Reish Lakish: the clause teaches that cutting the majority suffices, so the slaughter is valid even without completion. -/
namespace Talmud.ReishLakishOnMajorityForTheDailyOffering
open Catalog

def paragraph22 : List String := ["ואף", "רשב\"ל", "סבר", "רישא", "בחולין", "וסיפא", "בקדשים", "דאמר", "רשב\"ל", "מאחר", "ששנינו", "רובו", "של", "אחד", "כמוהו", "למה", "שנינו", "רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה"]
def paragraph23 : List String := ["לפי", "ששנינו", "הביאו", "לו", "את", "התמיד", "קרצו", "ומירק", "אחר", "שחיטתו", "על", "ידו", "יכול", "לא", "מירק", "יהא", "פסול", "לכך", "שנינו", "רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה"]

def words : List String := paragraph22 ++ paragraph23
abbrev validCut (bird firstSiman secondSiman : Bool) := if bird then firstSiman else firstSiman && secondSiman
abbrev validWithoutCompletion (majorityCut completed : Bool) := majorityCut || completed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["רשב\"ל"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 8 = ["למה", "שנינו", "רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה"]) ∧
    (validCut true true s = true ∧ validCut false true false = false ∧ validCut false true true = true ∧ validCut b false s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 35).take 5 = ["יכול", "לא", "מירק", "יהא", "פסול"]) ∧
    (validWithoutCompletion true c = true ∧ validWithoutCompletion false true = true ∧ validWithoutCompletion false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ReishLakishOnMajorityForTheDailyOffering
