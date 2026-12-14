import VerifiedTalmud.Catalog
/-! 7a:23–24. Count the verb of asking in Rabbi Yoḥanan’s report from Rabbi Yose. The opening count announces three requests, but only the first two are detailed in these paragraphs. The last request in this excerpt separates the citations even though both cite the same verse. -/
namespace Talmud.MosesPresenceRequests
open Catalog

def paragraph23 : List String := ["וא\"ר", "יוחנן", "משום", "ר'", "יוסי", "שלשה", "דברים", "בקש", "משה", "מלפני", "הקב\"ה", "ונתן", "לו", "בקש", "שתשרה", "שכינה", "על", "ישראל", "ונתן", "לו", "שנאמר", "(שמות", "לג,", "טז)", "הלוא", "בלכתך", "עמנו"]
def paragraph24 : List String := ["בקש", "שלא", "תשרה", "שכינה", "על", "עובדי", "כוכבים", "ונתן", "לו", "שנאמר", "(שמות", "לג,", "טז)", "ונפלינו", "אני", "ועמך"]

def words : List String := paragraph23 ++ paragraph24
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 7).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 1 = ["יוסי"]) else
  if p = «moses» then decide ((words.drop 8).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «moses» = true ∧
     (words.drop 5).take 4 = ["שלשה", "דברים", "בקש", "משה"] ∧
     (words.drop 13).take 5 = ["בקש", "שתשרה", "שכינה", "על", "ישראל"] ∧
     (words.drop 27).take 4 = ["בקש", "שלא", "תשרה", "שכינה"]) ∧
    (hits.map (fun n => letters (words.getD (n+1) "")) = ["משה","שתשרה","שלא"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «moses» = true ∧
     (words.drop 24).take 3 = ["הלוא", "בלכתך", "עמנו"] ∧
     (words.drop 40).take 3 = ["ונפלינו", "אני", "ועמך"]) ∧
    (24 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 40) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesPresenceRequests
