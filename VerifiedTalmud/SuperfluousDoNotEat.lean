import VerifiedTalmud.Catalog
/-! 24a:6–7. The flags mark a sacred item and its disqualification. Rabbi Elazar is not linked, since the name has several bearers. Value 0 is its own case, 1 is eating in other prohibitions, and 2 is benefit from them. -/
namespace Talmud.SuperfluousDoNotEat
open Catalog

def paragraph6 : List String := ["והאי", "לא", "יאכל", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדרבי", "אלעזר", "דאמר", "ר'", "אלעזר", "לא", "יאכל", "כי", "קדש", "הוא", "כל", "שבקדש", "פסול", "בא", "הכתוב", "ליתן", "לא", "תעשה", "על", "אכילתו"]
def paragraph7 : List String := ["אמר", "אביי", "לעולם", "מקרא", "קמא", "ואיפוך", "דליכתוב", "באש", "תשרף", "ולא", "בעי", "לא", "תאכל", "מה", "תלמוד", "לומר", "לא", "תאכל", "אם", "אינו", "ענין", "לגופו", "דנפקא", "ליה", "מדרבי", "אלעזר", "תנהו", "ענין", "לכל", "איסורין", "שבתורה", "ואם", "אינו", "ענין", "לאכילה", "תנהו", "ענין", "לאיסור", "הנאה"]

def words : List String := paragraph6 ++ paragraph7
abbrev prohibitionApplies (sacred disqualified : Bool) := sacred && disqualified
abbrev appliedTo (neededForOwnCase neededForEating : Bool) : Nat := if neededForOwnCase then 0 else if neededForEating then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 29).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 10 = ["כל", "שבקדש", "פסול", "בא", "הכתוב", "ליתן", "לא", "תעשה", "על", "אכילתו"]) ∧
    (prohibitionApplies true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 55).take 13 = ["תנהו", "ענין", "לכל", "איסורין", "שבתורה", "ואם", "אינו", "ענין", "לאכילה", "תנהו", "ענין", "לאיסור", "הנאה"]) ∧
    (appliedTo false true = 1 ∧ appliedTo false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuperfluousDoNotEat
