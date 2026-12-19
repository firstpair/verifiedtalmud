import VerifiedTalmud.Catalog
/-! 43a:9–11. The extended wording is read for two conclusions. Model only additional profanation of the person. Even an earlier trigger supplies no new case when that status already holds. Rabbi Yoḥanan sees no practical split. In Reish Lakish’s alternative compare a dying person with a corpse, keeping actual transmission tied to death on both readings. -/
namespace Talmud.ProfanationAndTransmissionOfImpurity
open Catalog

def paragraph9 : List String := ["ולמ\"ד", "במותם", "הכתיב", "להחלו", "להחלו", "להכי", "הוא", "דאתא", "במי", "שאינו", "מחולל", "יצא", "זה", "שמחולל", "ועומד"]
def paragraph10 : List String := ["ולמ\"ד", "מלהחלו", "הא", "מיבעי", "ליה", "להאי", "סברא", "א\"כ", "לימא", "קרא", "להחל", "מאי", "להחלו", "שמעת", "מינה", "תרתי"]
def paragraph11 : List String := ["מיתיבי", "אדם", "אינו", "מטמא", "אלא", "עד", "שתצא", "נפשו", "ואפילו", "מגוייד", "ואפילו", "גוסס", "ולמ\"ד", "מלהחלו", "הא", "קתני", "דאינו", "מטמא", "לענין", "טמויי", "עד", "דנפקא", "נפשיה", "לענין", "אתחולי", "הא", "איתחיל:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
def context43ap6 : List String := ["מאי", "בינייהו", "אמר", "ר'", "יוחנן", "משמעות", "דורשין", "איכא", "בינייהו", "ר\"ל", "אמר", "גוסס", "איכא", "בינייהו", "למאן", "דאמר", "מלהחלו", "אפילו", "גוסס", "למ\"ד", "במותם", "עד", "שימות", "אין", "גוסס", "לא"]
inductive State where
  | ordinary | dying | dead
  deriving DecidableEq
def transmits (s : State) := s == .dead
def newProfanation (early prior : Bool) (s : State) :=
  !prior && (transmits s || (early && s == .dying))
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context43ap6.drop 3).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context43ap6.drop 9).take 2 = ["ר\"ל", "אמר"]) else
  false

theorem textualCase (early : Bool) (s : State) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 7 = ["במי", "שאינו", "מחולל", "יצא", "זה", "שמחולל", "ועומד"] ∧
     (words.drop 23).take 8 = ["לימא", "קרא", "להחל", "מאי", "להחלו", "שמעת", "מינה", "תרתי"]) ∧
    (((context43ap6.drop 14).take 5 = ["למאן", "דאמר", "מלהחלו", "אפילו", "גוסס"]) ∧ (newProfanation early true s = false ∧ newProfanation early false .dead = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases early <;> cases s <;> decide

theorem consequence (s : State) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 7 = ["אדם", "אינו", "מטמא", "אלא", "עד", "שתצא", "נפשו"] ∧
     (words.drop 39).take 4 = ["ואפילו", "מגוייד", "ואפילו", "גוסס"] ∧
     (words.drop 49).take 9 = ["לענין", "טמויי", "עד", "דנפקא", "נפשיה", "לענין", "אתחולי", "הא", "איתחיל:"]) ∧
    (((context43ap6.drop 5).take 4 = ["משמעות", "דורשין", "איכא", "בינייהו"] ∧ (context43ap6.drop 14).take 5 = ["למאן", "דאמר", "מלהחלו", "אפילו", "גוסס"]) ∧ ((newProfanation true false s ≠ transmits s ↔ s = .dying) ∧ newProfanation false false s = transmits s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProfanationAndTransmissionOfImpurity
