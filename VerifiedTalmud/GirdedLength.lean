import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GirdedLength
open Catalog

/- SOURCE: Zevachim 18b:2–6.
MODELING: Consider intact garments made too long or too short. A belt can take up excess but cannot supply missing cloth. Compare Samuel with Zeira’s reading of Rav. -/

def fit (p : Person) excess (corrected : Prop) :=
 (p=«shmuel-(amora)» ∧ (excess)) ∨ (p=rav ∧ (excess ∧ corrected))

def attribution2 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מרושלין", "כשרין", "מסולקין", "פסולין", "והתניא", "מסולקין", "כשרין", "אמר", "רמי", "בר", "חמא", "לא", "קשיא", "כאן", "שסילקן", "על", "ידי", "אבנט", "כאן", "דליתניהו", "מעיקרא", "כלל"]
def attribution4 : List String := ["רב", "הונא", "איקלע", "לארגיזא", "רמא", "ליה", "בר", "אושפיזכניה", "מי", "אמר", "שמואל", "מרושלין", "כשרין", "ומסולקין", "פסולין", "והתניא", "מסולקין", "כשרין", "א\"ל", "בר", "מינה", "דההיא", "דשנייה", "רמי", "בר", "חמא"]
def attribution6 : List String := ["אמר", "רבי", "זירא", "רב", "חדא", "תני", "מרושלין", "שסילקן", "ע\"י", "אבנט", "כשרין"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rami-b-hama» then decide ((attribution2.drop 13).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-huna» then decide ((attribution4.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rav-zera» then decide ((attribution6.drop 1).take 2 = ["רבי", "זירא"]) else
  false

theorem contrast excess (corrected : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rami-b-hama» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-zera» = true) ∧
    (fit «shmuel-(amora)» excess corrected ∧ ¬fit rav excess corrected ↔ excess ∧ ¬corrected) := by
  refine ⟨by decide, ?_⟩
  have ne : «shmuel-(amora)» ≠ rav := by decide
  unfold fit; grind

theorem intersection excess (corrected : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rami-b-hama» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-zera» = true) ∧
    (fit «shmuel-(amora)» excess corrected ∧ fit rav excess corrected ↔ excess ∧ corrected) := by
  refine ⟨by decide, ?_⟩
  have ne : «shmuel-(amora)» ≠ rav := by decide
  unfold fit; grind

end Talmud.GirdedLength
