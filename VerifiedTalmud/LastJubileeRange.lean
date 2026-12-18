import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LastJubileeRange
open Catalog

/- SOURCE: Sanhedrin 97b:2.
MODELING: Take Elijah's minimum and the last-cycle reading conditionally. Use fifty years per Jubilee as in the English, with elapsed years indexed from zero. No date or completed interval is predicted. -/

def possible (p : Person) (cycles : Nat) (offset : Nat) (year : Nat) := p=«elijah» ∧ 85≤cycles ∧ offset<50 ∧ year+50=50*cycles+offset

def attribution2 : List String := ["אמר", "ליה", "אליהו", "לרב", "יהודה", "אחוה", "דרב", "סלא", "חסידא", "אין", "העולם", "פחות", "משמונים", "וחמשה", "יובלות", "וביובל", "האחרון", "בן", "דוד", "בא", "אמר", "ליה", "בתחילתו", "או", "בסופו", "אמר", "ליה", "איני", "יודע", "כלה", "או", "אינו", "כלה", "אמר", "ליה", "איני", "יודע", "רב", "אשי", "אמר", "הכי", "א\"ל", "עד", "הכא", "לא", "תיסתכי", "ליה", "מכאן", "ואילך", "איסתכי", "ליה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-brother-of-rav-salla-hasida» then decide ((attribution2.drop 3).take 6 = ["לרב", "יהודה", "אחוה", "דרב", "סלא", "חסידא"]) else
  if p = «rav-ashi» then decide ((attribution2.drop 37).take 2 = ["רב", "אשי"]) else
  false

theorem earliestElapsedCount (cycles : Nat) (offset : Nat) (year : Nat) : (participant «rav-yehudah-brother-of-rav-salla-hasida» = true ∧
     participant «rav-ashi» = true) ∧
    (possible «elijah» cycles offset year → 4200≤year ∧ year<50*cycles) := by
  refine ⟨by decide, ?_⟩
  unfold possible at *
  grind

theorem uncertainEndpoint (cycles : Nat) (offset : Nat) (year : Nat) : (participant «rav-yehudah-brother-of-rav-salla-hasida» = true ∧
     participant «rav-ashi» = true) ∧
    (possible «elijah» cycles offset year → year<4250 → cycles=85 ∧ possible «elijah» 85 0 4200 ∧ possible «elijah» 85 49 4249) := by
  refine ⟨by decide, ?_⟩
  unfold possible at *
  grind

end Talmud.LastJubileeRange
