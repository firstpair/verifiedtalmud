import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EstateHorizon
open Catalog

/- SOURCE: Bava Batra 139b:7–9.
MODELING: Measure support in complete months for both groups at a fixed rate, with one common horizon to majority. Hebrew paragraph six is the chapter closing, omitted in English. -/

def qualifies (p : Person) months (horizon : Nat) :=
 (p=rav ∧ (12≤months)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (horizon≤months))

def attribution7 : List String := ["מתני׳", "מי", "שמת", "והניח", "בנים", "ובנות", "בזמן", "שהנכסים", "מרובין", "הבנים", "יירשו", "והבנות", "יזונו", "נכסים", "מועטין", "הבנות", "יזונו", "והבנים", "ישאלו", "על", "הפתחים", "אדמון", "אומר", "בשביל", "שאני", "זכר", "הפסדתי", "אמר", "רבן", "גמליאל", "רואה", "אני", "את", "דברי", "אדמון:"]
def attribution8 : List String := ["גמ׳", "וכמה", "מרובין", "אמר", "רב", "יהודה", "אמר", "רב", "כדי", "שיזונו", "מהן", "אלו", "ואלו", "שנים", "עשר", "חדש", "כי", "אמריתא", "קמיה", "דשמואל", "אמר", "זו", "דברי", "רבן", "גמליאל", "בר", "רבי", "אבל", "חכמים", "אומרים", "כדי", "שיזונו", "מהן", "אלו", "ואלו", "עד", "שיבגרו"]
def attribution9 : List String := ["איתמר", "נמי", "כי", "אתא", "רבין", "אמר", "ר'", "יוחנן", "ואמרי", "לה", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "כל", "שיזונו", "מהן", "אלו", "ואלו", "עד", "שיבגרו", "הן", "מרובין", "פחות", "מכאן", "הרי", "אלו", "מועטין"]

def participant (p : Person) : Bool :=
  if p = «admon» then decide ((attribution7.drop 21).take 2 = ["אדמון", "אומר"]) else
  if p = «rabban-gamliel» then decide ((attribution7.drop 28).take 2 = ["רבן", "גמליאל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution8.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution8.drop 19).take 1 = ["דשמואל"]) else
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((attribution8.drop 23).take 4 = ["רבן", "גמליאל", "בר", "רבי"]) else
  if p = «ravin» then decide ((attribution9.drop 4).take 1 = ["רבין"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution9.drop 11).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem contrast months (horizon : Nat) : (participant «admon» = true ∧
     participant «rabban-gamliel» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabban-gamliel-b-rabbi-(iii)» = true ∧
     participant «ravin» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (qualifies rav months horizon ∧ ¬qualifies «rabbi-yochanan-b-napacha» months horizon ↔ 12≤months ∧ months<horizon) := by
  refine ⟨by decide, ?_⟩
  have ne : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold qualifies; grind

theorem intersection months (horizon : Nat) : (participant «admon» = true ∧
     participant «rabban-gamliel» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabban-gamliel-b-rabbi-(iii)» = true ∧
     participant «ravin» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (qualifies «rabbi-yochanan-b-napacha» months horizon ∧ ¬qualifies rav months horizon ↔ horizon≤months ∧ months<12) := by
  refine ⟨by decide, ?_⟩
  have ne : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold qualifies; grind

end Talmud.EstateHorizon
