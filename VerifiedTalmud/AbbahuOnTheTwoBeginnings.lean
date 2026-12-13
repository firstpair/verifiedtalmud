import VerifiedTalmud.Catalog
/-! 57a:5. Rabbi Abbahu reports that the two speakers refer to different stages. Under his reconciliation, any complete assignment of disagreement agrees with the rule that excludes only the beginning of the wedding canopy. Any interpretation that identifies the beginnings while requiring conflicting answers there is impossible. In contrast the two endings agree in every reconciled reading. -/
namespace Talmud.AbbahuOnTheTwoBeginnings
open Catalog

def words : List String := ["כי", "אתא", "רבין", "אמר", "רבי", "שמעון", "בן", "פזי", "אמר", "רבי", "יהושע", "בן", "לוי", "משום", "בר", "קפרא", "מחלוקת", "לבסוף", "אבל", "בתחלה", "דברי", "הכל", "מוחלת", "ורבי", "יוחנן", "אמר", "בין", "בזו", "ובין", "בזו", "מחלוקת", "אמר", "רבי", "אבהו", "לדידי", "מיפרשא", "לי", "מיניה", "דרבי", "יוחנן", "דאנא", "ורבי", "יהושע", "בן", "לוי", "לא", "פלגינן", "אהדדי", "מאי", "לבסוף", "דאמר", "רבי", "יהושע", "בן", "לוי", "סוף", "חופה", "ומאי", "תחלה", "תחלת", "חופה", "וכי", "קאמינא", "אנא", "בין", "בזו", "בין", "בזו", "מחלוקת", "תחלת", "ביאה", "וסוף", "ביאה"]

inductive Stage where
 | canopyStart | canopyEnd | unionStart | unionEnd
 deriving DecidableEq
def reconciles (d : Stage → Bool) :=
  d .canopyStart = false ∧ d .canopyEnd = true ∧ d .unionStart = true ∧ d .unionEnd = true

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 4).take 4 = ["רבי", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 9).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «bar-kappara» then decide ((words.drop 14).take 2 = ["בר", "קפרא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 32).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (f : Stage → Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 34).take 6 = ["לדידי", "מיפרשא", "לי", "מיניה", "דרבי", "יוחנן"] ∧
     (words.drop 59).take 2 = ["תחלת", "חופה"] ∧
     (words.drop 69).take 4 = ["תחלת", "ביאה", "וסוף", "ביאה"]) ∧
    (reconciles f → ∀ s, (f s = false ↔ s = .canopyStart)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨a,b,c,d⟩ s
  cases s <;> simp [a,b,c,d]

theorem consequence (f : Stage → Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 49).take 8 = ["לבסוף", "דאמר", "רבי", "יהושע", "בן", "לוי", "סוף", "חופה"] ∧
     (words.drop 63).take 10 = ["אנא", "בין", "בזו", "בין", "בזו", "מחלוקת", "תחלת", "ביאה", "וסוף", "ביאה"]) ∧
    (reconciles f → f .canopyStart ≠ f .unionStart ∧ f .canopyEnd = f .unionEnd) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨a,b,c,d⟩; simp [a,b,c,d]

end Talmud.AbbahuOnTheTwoBeginnings
