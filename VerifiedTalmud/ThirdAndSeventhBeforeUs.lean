import VerifiedTalmud.Catalog
/-! 22b:12–13. The sprinklings are on the third and the seventh day; the gap is four days, which the am ha’aretz must spend before us. The flags mark the stringency at the start and that the question concerns the end. Because he was treated strictly at the start, he is treated leniently at the end. -/
namespace Talmud.ThirdAndSeventhBeforeUs
open Catalog

def paragraph12 : List String := ["ואגופו", "מי", "מהימן", "והתניא", "חבר", "שבא", "להזות", "מזין", "עליו", "מיד", "עם", "הארץ", "שבא", "להזות", "אין", "מזין", "עליו", "עד", "שיעשה", "בפנינו", "שלישי", "ושביעי"]
def paragraph13 : List String := ["אלא", "אמר", "אביי", "מתוך", "חומר", "שהחמרת", "עליו", "בתחילתו", "הקלת", "עליו", "בסופו:"]

def words : List String := paragraph12 ++ paragraph13
abbrev gap (third seventh : Nat) : Nat := seventh - third
abbrev trustedAtEnd (strictAtStart atEnd : Bool) : Bool := strictAtStart && atEnd

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 22).take 3 = ["אלא", "אמר", "אביי"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 5 = ["עד", "שיעשה", "בפנינו", "שלישי", "ושביעי"]) ∧
    (gap 3 s = 4 ↔ s = 7) := by
  refine ⟨by decide, ?_⟩
  unfold gap
  omega

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 7 = ["מתוך", "חומר", "שהחמרת", "עליו", "בתחילתו", "הקלת", "עליו"]) ∧
    (trustedAtEnd true true = true ∧ trustedAtEnd false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThirdAndSeventhBeforeUs
