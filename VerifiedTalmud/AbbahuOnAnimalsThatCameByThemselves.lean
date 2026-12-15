import VerifiedTalmud.Catalog
/-! 116a:11–12. Rabbi Abbahu reads “and they that went in” as those that came of their own accord: the pure ones came by themselves. The flag marks an animal that came alone. The Master’s phrase “all were sacrificed as burnt offerings” is corrected to include peace offerings, since Exodus 24:5 mentions peace offerings. The flags mark the two kinds. -/
namespace Talmud.AbbahuOnAnimalsThatCameByThemselves
open Catalog

def paragraph11 : List String := ["רבי", "אבהו", "אמר", "אמר", "קרא", "(בראשית", "ז,", "טז)", "והבאים", "זכר", "ונקבה", "הבאין", "מאיליהן"]
def paragraph12 : List String := ["אמר", "מר", "והכל", "קרבו", "עולות", "עולות", "אין", "שלמים", "לא", "והא", "כתיב", "(שמות", "כד,", "ה)", "ויזבחו", "זבחים", "שלמים", "לה'", "פרים", "אלא", "אימא", "הכל", "קרבו", "עולות", "[ושלמים"]

def words : List String := paragraph11 ++ paragraph12
abbrev noahKnew (p : Person) (cameAlone : Bool) : Bool := decide (p = «rabbi-abahu») && cameAlone
abbrev offeredBeforeSinai (burnt peace : Bool) : Bool := burnt || peace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["רבי", "אבהו", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 8).take 5 = ["והבאים", "זכר", "ונקבה", "הבאין", "מאיליהן"]) ∧
    (noahKnew «rabbi-abahu» c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 32).take 5 = ["אלא", "אימא", "הכל", "קרבו", "עולות"]) ∧
    (offeredBeforeSinai true p = true ∧ offeredBeforeSinai false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AbbahuOnAnimalsThatCameByThemselves
