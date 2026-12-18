import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 99b:6. CALCULATION The ratio in Judah’s teaching, using 24 log per seah and four quarter-log units per log. -/
namespace Talmud.BrineProportion
open Catalog

def quarters (p : Person) (seah : Nat) := if p = «rabbi-yehudah-b-ilai» then seah*24*4 else 0

def attribution6 : List String := ["אמר", "ליה", "דלמא", "שאני", "שאור", "דחימוצו", "קשה", "אמר", "ליה", "אדכרתן", "מילתא", "דאמר", "רבי", "יוסי", "בר'", "חנינא", "לא", "כל", "השיעורין", "שוין", "שהרי", "ציר", "שיעורו", "קרוב", "למאתים", "דתנן", "דג", "טמא", "צירו", "אסור", "רבי", "יהודה", "אומר", "רביעית", "בסאתים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution6.drop 12).take 4 = ["רבי", "יוסי", "בר'", "חנינא"]) else
  false

theorem gap : (participant «rabbi-yose-b-chanina» = true) ∧
    (quarters «rabbi-yehudah-b-ilai» 2 < 200 ∧ 200 - quarters «rabbi-yehudah-b-ilai» 2 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem scale (n : Nat) :
    (participant «rabbi-yose-b-chanina» = true) ∧
    (quarters «rabbi-yehudah-b-ilai» (2*n) + 8*n = 200*n) := by
  refine ⟨by decide, ?_⟩
  simp [quarters]; omega

end Talmud.BrineProportion
