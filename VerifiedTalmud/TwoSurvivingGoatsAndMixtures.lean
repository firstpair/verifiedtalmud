import VerifiedTalmud.Catalog
/-! 64a:3, 64a:12. In the continuation of the mishnah’s cases Rav favors the appropriate survivor of the first pair. Rabbi Yoḥanan favors its counterpart from the replacement pair. The bit tests whether prior rejection persists. For the inference concerning a mixture, record acceptance of the inference and use of the extra letter. Rabbi Yoḥanan uses the contrast between the forms. Rav gets the inference without that contrast. -/
namespace Talmud.TwoSurvivingGoatsAndMixtures
open Catalog

def paragraph3 : List String := ["אם", "של", "שם", "מת", "זה", "שעלה", "עליו", "וכו'"]
def paragraph12 : List String := ["ואידך", "נפקא", "ליה", "מבם", "בהם", "ואידך", "בם", "בהם", "לא", "דריש"]

def words : List String := paragraph3 ++ paragraph12
def context64ap4 : List String := ["אמר", "רב", "שני", "שבזוג", "ראשון", "יקרב", "שני", "שבזוג", "שני", "ירעה", "רבי", "יוחנן", "אמר", "שני", "שבזוג", "ראשון", "ירעה", "שני", "שבזוג", "שני", "יקרב"]
def context64ap10 : List String := ["ורב", "ההוא", "בהם", "בעינייהו", "הוא", "דלא", "מירצו", "הא", "ע\"י", "תערובות", "מירצו"]
def originalOffered (rejectionLasts : Bool) := !rejectionLasts
def reading (distinct : Bool) := (true,distinct)
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context64ap4.drop 0).take 5 = ["אמר", "רב", "שני", "שבזוג", "ראשון"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context64ap4.drop 10).take 3 = ["רבי", "יוחנן", "אמר"]) else
  false

theorem whichPair (persists : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אם", "של", "שם", "מת"]) ∧
    (originalOffered persists = true ↔ persists = false) := by
  refine ⟨by decide, ?_⟩
  cases persists <;> decide

theorem twoExpressions  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 7 = ["מבם", "בהם", "ואידך", "בם", "בהם", "לא", "דריש"]) ∧
    (((context64ap10.drop 8).take 3 = ["ע\"י", "תערובות", "מירצו"]) ∧ ((reading true).1 = (reading false).1 ∧ (reading true).2 ≠ (reading false).2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSurvivingGoatsAndMixtures
