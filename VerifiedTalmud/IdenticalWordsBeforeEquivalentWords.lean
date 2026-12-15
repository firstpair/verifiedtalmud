import VerifiedTalmud.Catalog
/-! 2b:2–4. The first coordinate marks selection of identical wording, the second a semantic alternative. Treat the two verbs as equivalent here. Vary the availability of an identical term. -/
namespace Talmud.IdenticalWordsBeforeEquivalentWords
open Catalog

def paragraph2 : List String := ["ואימא", "צוה", "דקרבנות", "דכתיב", "(ויקרא", "ז,", "לח)", "ביום", "צותו", "את", "בני", "ישראל", "דנין", "צוה", "מצוה", "ואין", "דנין", "צותו", "מצוה"]
def paragraph3 : List String := ["ומאי", "נפקא", "מינה", "והתנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "יד,", "לט)", "ושב", "הכהן", "ובא", "הכהן", "זו", "היא", "שיבה", "זו", "היא", "ביאה"]
def paragraph4 : List String := ["הני", "מילי", "היכא", "דליכא", "דדמי", "ליה", "אבל", "היכא", "דאיכא", "דדמי", "ליה", "מדדמי", "ליה", "ילפינן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev selected (exactMatch equivalent : Bool) := (exactMatch,!exactMatch && equivalent)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 7 = ["דנין", "צוה", "מצוה", "ואין", "דנין", "צותו", "מצוה"] ∧
     (words.drop 46).take 7 = ["היכא", "דאיכא", "דדמי", "ליה", "מדדמי", "ליה", "ילפינן"]) ∧
    (selected true e = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 4 = ["והתנא", "דבי", "רבי", "ישמעאל"] ∧
     (words.drop 29).take 10 = ["ושב", "הכהן", "ובא", "הכהן", "זו", "היא", "שיבה", "זו", "היא", "ביאה"] ∧
     (words.drop 39).take 6 = ["הני", "מילי", "היכא", "דליכא", "דדמי", "ליה"]) ∧
    ((selected x true).2 = true ↔ x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.IdenticalWordsBeforeEquivalentWords
