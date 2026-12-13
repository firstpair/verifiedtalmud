import VerifiedTalmud.Catalog
/-! 16b:2. Separate the variants by the recipient of the question. The profile with the family title is explicitly supported only by the expanded version. -/
namespace Talmud.NadavReportedRecipients
open Catalog

def words : List String := ["בעא", "מיניה", "רבי", "שמואל", "בר", "נדב", "מרבי", "חנינא", "ואמרי", "לה", "רבי", "שמואל", "בר", "נדב", "חתניה", "דרבי", "חנינא", "מרבי", "חנינא", "ואמרי", "לה", "מרבי", "יהושע", "בן", "לוי", "מה", "נשתנה", "מצורע", "שאמרה", "תורה", "(ויקרא", "יג,", "מו)", "בדד", "ישב", "מחוץ", "למחנה", "מושבו", "הוא", "הבדיל", "בין", "איש", "לאשתו", "בין", "איש", "לרעהו", "לפיכך", "אמרה", "תורה", "בדד", "ישב", "וגו'"]

inductive Report where | short | family | alternative deriving DecidableEq
def recipient : Report → Person
  | .alternative => «rabbi-yehoshua-b-levi»
  | _ => «rabbi-chanina-b-chama»
def detailed (p : Person) (r : Report) : Prop := p = «rabbi-shmuel-b-nadav-the-son-in-law-of-rabbi-hanina» ∧ r = .family

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nadav-the-son-in-law-of-rabbi-hanina» then decide ((words.drop 10).take 7 = ["רבי", "שמואל", "בר", "נדב", "חתניה", "דרבי", "חנינא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 6).take 2 = ["מרבי", "חנינא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 21).take 4 = ["מרבי", "יהושע", "בן", "לוי"]) else
  false

theorem incomplete  :
    (inPassage «rabbi-shmuel-b-nadav-the-son-in-law-of-rabbi-hanina» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 8 = ["בעא", "מיניה", "רבי", "שמואל", "בר", "נדב", "מרבי", "חנינא"] ∧
     (words.drop 14).take 5 = ["חתניה", "דרבי", "חנינא", "מרבי", "חנינא"]) ∧
    (detailed «rabbi-shmuel-b-nadav-the-son-in-law-of-rabbi-hanina» .family ∧ recipient .family = «rabbi-chanina-b-chama» ∧ recipient .short = recipient .family ∧ Report.short ≠ Report.family) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨rfl,rfl⟩, rfl, rfl, by decide⟩

theorem alternative (r : Report) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 19).take 6 = ["ואמרי", "לה", "מרבי", "יהושע", "בן", "לוי"] ∧
     (words.drop 33).take 2 = ["בדד", "ישב"]) ∧
    (recipient r = «rabbi-yehoshua-b-levi» ↔ r = .alternative) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NadavReportedRecipients
