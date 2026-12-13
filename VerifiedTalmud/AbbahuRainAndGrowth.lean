import VerifiedTalmud.Catalog
/-! 6b:7. The four verb positions form a strictly ordered sequence from descent through saturation and birth to growth. Both Rabbi Abbahu’s gloss and Rav Yehudah’s analogy precede every verb in the supporting sequence. -/
namespace Talmud.AbbahuRainAndGrowth
open Catalog

def words : List String := ["אמר", "רבי", "אבהו", "מאי", "לשון", "רביעה", "דבר", "שרובע", "את", "הקרקע", "כדרב", "יהודה", "דאמר", "רב", "יהודה", "מיטרא", "בעלה", "דארעא", "הוא", "שנאמר", "(ישעיהו", "נה,", "י)", "כי", "כאשר", "ירד", "הגשם", "והשלג", "מן", "השמים", "ושמה", "לא", "ישוב", "כי", "אם", "הרוה", "את", "הארץ", "והולידה", "והצמיחה"]

def phases : List Nat := [25, 35, 38, 39]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רבי", "אבהו"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 23).take 5 = ["כי", "כאשר", "ירד", "הגשם", "והשלג"] ∧
     (words.drop 35).take 5 = ["הרוה", "את", "הארץ", "והולידה", "והצמיחה"]) ∧
    (phases.Pairwise (· < ·) ∧ phases.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 4 = ["דבר", "שרובע", "את", "הקרקע"] ∧
     (words.drop 15).take 4 = ["מיטרא", "בעלה", "דארעא", "הוא"] ∧
     (words.drop 38).take 1 = ["והולידה"]) ∧
    (phases.all (fun i => 7 < i && 16 < i) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbahuRainAndGrowth
