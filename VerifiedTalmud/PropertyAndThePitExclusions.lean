import VerifiedTalmud.Catalog
/-! 54a:10. Apply only the death or destruction rule at issue. For a person the initial ownership test is a proposed premise of the question. Under the two exclusions it cannot establish liability for either exceptional class. He includes vessels, retaining the exclusion of human death. Rava leaves the role of the word donkey difficult on this view. -/
namespace Talmud.PropertyAndThePitExclusions
open Catalog

def words : List String := ["אלא", "אמר", "קרא", "(שמות", "כא,", "לד)", "כסף", "ישיב", "לבעליו", "לרבות", "כל", "דאית", "ליה", "בעלים", "א\"ה", "אפילו", "כלים", "ואדם", "נמי"]

def context54ap11 : List String := ["אמר", "קרא", "שור", "ולא", "אדם", "חמור", "ולא", "כלים", "ולרבי", "יהודה", "דקא", "מרבי", "להו", "לכלים", "בשלמא", "שור", "ממעט", "ביה", "אדם", "אלא", "חמור", "מאי", "ממעט", "ביה"]
def context54ap12 : List String := ["אלא", "אמר", "רבא", "חמור", "דבור", "לרבי", "יהודה", "ושה", "דאבידה", "לדברי", "הכל", "קשיא:"]
inductive Victim where
  | beast | vessel | person
  deriving DecidableEq
def covered (yehuda hasOwner : Bool) (x : Victim) :=
  hasOwner && (x == .beast || (yehuda && x == .vessel))
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context54ap11.drop 8).take 6 = ["ולרבי", "יהודה", "דקא", "מרבי", "להו", "לכלים"]) else
  if p = «rava» then decide ((context54ap12.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (x : Victim) :
    ((words.drop 6).take 3 = ["כסף", "ישיב", "לבעליו"] ∧
     (words.drop 9).take 5 = ["לרבות", "כל", "דאית", "ליה", "בעלים"] ∧
     (words.drop 15).take 4 = ["אפילו", "כלים", "ואדם", "נמי"]) ∧
    (((context54ap11.drop 2).take 6 = ["שור", "ולא", "אדם", "חמור", "ולא", "כלים"]) ∧ (covered false true x = false ↔ x = .person ∨ x = .vessel)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Victim) (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 4 = ["אפילו", "כלים", "ואדם", "נמי"]) ∧
    (((context54ap11.drop 2).take 6 = ["שור", "ולא", "אדם", "חמור", "ולא", "כלים"] ∧ (context54ap12.drop 3).take 9 = ["חמור", "דבור", "לרבי", "יהודה", "ושה", "דאבידה", "לדברי", "הכל", "קשיא:"]) ∧ (covered true o x ≠ covered false o x ↔ o = true ∧ x = .vessel)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> cases o <;> decide

end Talmud.PropertyAndThePitExclusions
