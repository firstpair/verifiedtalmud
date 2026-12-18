import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OpposedMistakeCases
open Catalog

/- SOURCE: Pesachim 72a:12–15.
MODELING: In the two calendrical cases track only the liability judgments reported in Rabbi Meir's account. Pending denotes an outstanding Sabbath duty in the first case. Test the objection's comparison only under that common background. -/

def report (p : Person) (firstLiable : Prop) (secondLiable : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ firstLiable ∧ ¬secondLiable

def comparison (firstLiable : Prop) (secondLiable : Prop) (pending : Prop) := pending → (firstLiable → secondLiable)

def attribution12 : List String := ["אי", "הכי", "רבי", "מאיר", "אומר", "אף", "השוחט", "לשם", "אימורי", "ציבור", "פטור", "אע\"ג", "דקדים", "ושחטינהו", "לאימורי", "ציבור", "ברישא", "והתניא", "רבי", "חייא", "[מאבל", "ערב]", "א\"ר", "מאיר", "לא", "נחלקו", "ר'", "אליעזר", "ורבי", "יהושע", "על", "שהיו", "לו", "שני", "תינוקות", "אחד", "למול", "ערב", "שבת", "ואחד", "למול", "בשבת", "ושכח", "ומל", "את", "של", "ערב", "שבת", "בשבת", "דחייב"]
def attribution15 : List String := ["אמרי", "דבי", "רבי", "ינאי", "רישא", "כגון", "שקדם", "ומל", "של", "שבת", "בערב", "שבת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution12.drop 0).take 5 = ["אי", "הכי", "רבי", "מאיר", "אומר"]) else
  if p = «rabbi-chiyya» then decide ((attribution12.drop 17).take 3 = ["והתניא", "רבי", "חייא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution12.drop 24).take 4 = ["לא", "נחלקו", "ר'", "אליעזר"]) else
  if p = «rabbi-yannai» then decide ((attribution15.drop 0).take 4 = ["אמרי", "דבי", "רבי", "ינאי"]) else
  false

theorem limitOfComparison (firstLiable : Prop) (secondLiable : Prop) (pending : Prop) : (participant «rabbi-meir» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yannai» = true) ∧
    (report «rabbi-yehoshua-b-hananyah» firstLiable secondLiable → (comparison firstLiable secondLiable pending ↔ ¬pending)) := by
  refine ⟨by decide, ?_⟩
  unfold report comparison at *
  grind

theorem noBlanketInference (firstLiable : Prop) (secondLiable : Prop) (pending : Prop) : (participant «rabbi-meir» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yannai» = true) ∧
    (report «rabbi-yehoshua-b-hananyah» firstLiable secondLiable → comparison firstLiable secondLiable pending → ¬pending ∧ ¬(firstLiable → secondLiable)) := by
  refine ⟨by decide, ?_⟩
  unfold report comparison at *
  grind

end Talmud.OpposedMistakeCases
