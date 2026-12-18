import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HouseholdSurvivors
open Catalog

/- SOURCE: Bava Kamma 83a:2–3.
MODELING: Rabban Shimon ben Gamliel describes two groups of five hundred and two survivors. Assume a partition of the thousand and no information about the survivors' study group. -/

def account (p : Person) (torah : Nat) (greek : Nat) (lostTorah : Nat) (lostGreek : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ torah=500 ∧ greek=500 ∧ lostTorah≤torah ∧ lostGreek≤greek ∧ lostTorah+lostGreek+2=1000

def attribution2 : List String := ["וחכמת", "יונית", "מי", "אסירא", "והאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רשב\"ג", "(איכה", "ג,", "נא)", "עיני", "עוללה", "לנפשי", "מכל", "בנות", "עירי", "אלף", "ילדים", "היו", "בבית", "אבא", "חמש", "מאות", "מהם", "למדו", "תורה", "חמש", "מאות", "למדו", "חכמת", "יונית", "ולא", "נשתייר", "מהם", "אלא", "אני", "כאן", "ובן", "אחי", "אבא", "בעסיא"]
def attribution3 : List String := ["אמרי", "שאני", "בית", "רבן", "גמליאל", "שהיו", "קרובים", "למלכות", "וכדתניא", "המספר", "קומי", "הרי", "זה", "מדרכי", "האמורי", "אבטולמוס", "בר", "ראובן", "התירו", "לו", "לספר", "קומי", "מפני", "שהוא", "קרוב", "למלכות", "של", "בית", "רבן", "גמליאל", "התירו", "להם", "לספר", "בחכמת", "יונית", "מפני", "שקרובים", "למלכות:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution2.drop 7).take 2 = ["אמר", "שמואל"]) else
  if p = «rabban-gamliel» then decide ((attribution3.drop 1).take 4 = ["שאני", "בית", "רבן", "גמליאל"]) else
  if p = «avtolmos-bar-reuven» then decide ((attribution3.drop 15).take 3 = ["אבטולמוס", "בר", "ראובן"]) else
  false

theorem lowerBoundInEachGroup (torah : Nat) (greek : Nat) (lostTorah : Nat) (lostGreek : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabban-gamliel» = true ∧
     participant «avtolmos-bar-reuven» = true) ∧
    (account «rabban-shimon-b-gamliel-(ii)» torah greek lostTorah lostGreek → 498≤lostTorah ∧ 498≤lostGreek) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

theorem equalLosses (torah : Nat) (greek : Nat) (lostTorah : Nat) (lostGreek : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabban-gamliel» = true ∧
     participant «avtolmos-bar-reuven» = true) ∧
    (account «rabban-shimon-b-gamliel-(ii)» torah greek lostTorah lostGreek → (lostTorah=lostGreek ↔ torah=lostTorah+1 ∧ greek=lostGreek+1)) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.HouseholdSurvivors
