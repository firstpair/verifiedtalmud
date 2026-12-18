import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 41a:1–5. Compare the identity of the writer of the undertaking in the two reconstructions. The person who initiated release changes between readings. The underlying legal explanations remain distinct. -/
namespace Talmud.WritRoles
open Catalog

inductive Actor where | first | second | freed deriving DecidableEq
open Actor
def writer (teacher interpretation : Option Person) : Actor :=
  if teacher = some «rabban-shimon-b-gamliel-(ii)» then
    if interpretation = some «ulla» then second else first
  else freed

def attribution4 : List String := ["עולא", "אמר", "מי", "שיחררו", "רבו", "שני", "שורת", "הדין", "אין", "העבד", "חייב", "כלום", "במצות", "אלא", "מפני", "תיקון", "העולם", "שהרי", "יצא", "עליו", "שם", "בן", "חורין", "כופין", "את", "רבו", "ראשון", "ועושה", "אותו", "בן", "חורין", "וכותב", "שטר", "על", "דמיו", "רשב\"ג", "אומר", "אינו", "כותב", "אלא", "משחרר", "כותב"]
def attribution6 : List String := ["עולא", "מ\"ט", "לא", "אמר", "כרב", "אמר", "לך", "שני", "רבו", "קרית", "ליה"]

def participant (p : Person) : Bool :=
  if p = «ulla» then decide ((attribution4.drop 0).take 1 = ["עולא"]) else
  if p = «rav» then decide ((attribution6.drop 4).take 1 = ["כרב"]) else
  false

theorem invariant (t : Option Person) :
    (participant «ulla» = true ∧
     participant «rav» = true) ∧
    (writer t none = writer t (some «ulla») ↔ t ≠ some «rabban-shimon-b-gamliel-(ii)») := by
  refine ⟨by decide, ?_⟩
  unfold writer
  split <;> simp_all

theorem difference (i : Option Person) :
    (participant «ulla» = true ∧
     participant «rav» = true) ∧
    (writer (some «rabban-shimon-b-gamliel-(ii)») i ≠ writer none i) := by
  refine ⟨by decide, ?_⟩
  simp [writer]
  split <;> decide

theorem identify (i : Option Person) :
    writer (some «rabban-shimon-b-gamliel-(ii)») i = second ↔ i = some «ulla» := by
  simp [writer]

end Talmud.WritRoles
