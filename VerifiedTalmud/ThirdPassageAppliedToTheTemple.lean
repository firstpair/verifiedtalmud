import VerifiedTalmud.Catalog
/-! 7a:15–17. The first flag marks a passage needed for the impurity of sacred food, the second one written only alongside another needed verse. A passage not needed for sacred food is applied to defiling the Temple. Rabbi Abbahu is cited in the next objection. Rava learns by verbal analogy: “his impurity” is written in the sliding-scale passage and in the passage on the Temple; the analogy needs the word in both places. -/
namespace Talmud.ThirdPassageAppliedToTheTemple
open Catalog

def paragraph15 : List String := ["הוי", "אומר", "טומאת", "קודש", "ואם", "אינו", "ענין", "לטומאת", "קודש", "דנפקא", "ליה", "מדרבי", "תנהו", "ענין", "לטומאת", "מקדש"]
def paragraph16 : List String := ["והאי", "נמי", "מיבעי", "ליה", "איידי", "דבעי", "למכתב", "כרת", "לכדר'", "אבהו", "כתב", "נמי", "טמאות", "דלא", "סגי", "לה", "בלאו", "הכי"]
def paragraph17 : List String := ["אלא", "אמר", "רבא", "אתיא", "טומאתו", "טומאתו", "כתיב", "הכא", "(ויקרא", "ה,", "ג)", "לכל", "טומאתו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev teachesTemple (neededForSacredFood writtenAlong : Bool) := !neededForSacredFood || writtenAlong
abbrev analogy (wordHere wordThere : Bool) := wordHere && wordThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 24).take 3 = ["לכדר'", "אבהו", "כתב"]) else
  if p = «rava» then decide ((words.drop 34).take 4 = ["אלא", "אמר", "רבא", "אתיא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["תנהו", "ענין", "לטומאת", "מקדש"]) ∧
    (teachesTemple false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 3 = ["אתיא", "טומאתו", "טומאתו"]) ∧
    (analogy true true = true ∧ analogy true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdPassageAppliedToTheTemple
