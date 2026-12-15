import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:6–12. For the two classes of animal sacrifice model the answer that the result is a peace offering. Leave the other classes outside this step. Compare only the four listed classes. The school of Rabbi Yishmael permits analysis despite the unequal scope. -/
namespace Talmud.UnequalGeneralizationsAroundPeaceOfferings
open Catalog

def paragraph6 : List String := ["אימא", "שלמים", "אין", "מידי", "אחרינא", "לא", "אמר", "רבי", "אילא", "א\"ר", "יוחנן", "לזבח", "לרבות", "כל", "זבח"]
def paragraph7 : List String := ["אימא", "כל", "דשחיט", "להוי", "כמותה"]
def paragraph8 : List String := ["אי", "הוה", "כתיב", "לשלמים", "וזבח", "כדקאמרת", "השתא", "דכתיב", "לזבח", "שלמים", "לכל", "דשחיט", "ליה", "שלמים", "להוי"]
def paragraph9 : List String := ["אימא", "לזבח", "כלל", "שלמים", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "שלמים", "אין", "מידי", "אחרינא", "לא"]
def paragraph10 : List String := ["לה'", "הדר", "וכלל"]
def paragraph11 : List String := ["מתקיף", "לה", "ר'", "יעקב", "מנהר", "פקוד", "הא", "לא", "דמי", "כללא", "בתרא", "לכללא", "קמא", "כללא", "קמא", "מרבי", "זבחים", "ותו", "לא", "כללא", "בתרא", "לה'", "כל", "דלה'", "ואפי'", "לעופות", "ואפי'", "למנחות"]
def paragraph12 : List String := ["הא", "תנא", "דבי", "רבי", "ישמעאל", "בכללי", "ופרטי", "דריש", "כי", "האי", "גוונא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
inductive Kind where | peace | otherAnimal | bird | meal deriving DecidableEq
abbrev first (k : Kind) := k == .peace || k == .otherAnimal
abbrev last (_k : Kind) := true
abbrev outcome (k : Kind) : Option Kind := if first k then some .peace else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 7).take 2 = ["רבי", "אילא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-yaakov-of-nehar-pekod» then decide ((words.drop 57).take 4 = ["ר'", "יעקב", "מנהר", "פקוד"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 85).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 4 = ["לזבח", "לרבות", "כל", "זבח"] ∧
     (words.drop 28).take 7 = ["לזבח", "שלמים", "לכל", "דשחיט", "ליה", "שלמים", "להוי"]) ∧
    (outcome .otherAnimal = outcome .peace ∧ outcome .peace = some .peace) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Kind) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 52).take 3 = ["לה'", "הדר", "וכלל"] ∧
     (words.drop 68).take 6 = ["כללא", "קמא", "מרבי", "זבחים", "ותו", "לא"] ∧
     (words.drop 79).take 4 = ["ואפי'", "לעופות", "ואפי'", "למנחות"] ∧
     (words.drop 88).take 6 = ["בכללי", "ופרטי", "דריש", "כי", "האי", "גוונא"]) ∧
    (first k ≠ last k ↔ k = .bird ∨ k = .meal) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.UnequalGeneralizationsAroundPeaceOfferings
