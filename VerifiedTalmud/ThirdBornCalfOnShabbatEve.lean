import VerifiedTalmud.Catalog
/-! 65b:18. The first flag marks study of Sefer Yetzira, the second that it was Shabbat eve. They sat every Shabbat eve and studied it. Rav Oshaya is taken as rav-hoshaya (alias רב אושעיא); Rav Ḥanina is left unnamed, as the catalog has no plain Rav Ḥanina. A third-born calf (עיגלא תילתא), modeled as birth order three. -/
namespace Talmud.ThirdBornCalfOnShabbatEve
open Catalog

def words : List String := ["רב", "חנינא", "ורב", "אושעיא", "הוו", "יתבי", "כל", "מעלי", "שבתא", "ועסקי", "בספר", "יצירה", "ומיברו", "להו", "עיגלא", "תילתא", "ואכלי", "ליה"]

abbrev created (studied shabbatEve : Bool) : Bool := studied && shabbatEve
abbrev thirdBorn (n : Nat) : Bool := n == 3

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 2).take 2 = ["ורב", "אושעיא"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 4).take 8 = ["הוו", "יתבי", "כל", "מעלי", "שבתא", "ועסקי", "בספר", "יצירה"]) ∧
    (created s e = true ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence  :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 12).take 6 = ["ומיברו", "להו", "עיגלא", "תילתא", "ואכלי", "ליה"]) ∧
    (thirdBorn 3 = true ∧ thirdBorn 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdBornCalfOnShabbatEve
