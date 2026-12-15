import VerifiedTalmud.Catalog
/-! 47a:10. The first flag marks Rabbi Natan’s view, the second that the wife died. The first Tanna says the husband does not acquire these items. In the name of Rabbi Natan they said that the husband does acquire them when she dies. -/
namespace Talmud.FruitGarmentsAndVesselsOfTheDeadWife
open Catalog

def words : List String := ["ניסת", "יתר", "עליו", "הבעל", "שהוא", "אוכל", "כו':", "ת\"ר", "כתב", "לה", "פירות", "כסות", "וכלים", "שיבואו", "עמה", "מבית", "אביה", "לבית", "בעלה", "מתה", "לא", "זכה", "הבעל", "בדברים", "הללו", "משום", "רבי", "נתן", "אמרו", "זכה", "הבעל", "בדברים", "הללו"]

abbrev husbandGets (natanView wifeDied : Bool) : Bool := wifeDied && natanView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 27).take 1 = ["נתן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 19).take 6 = ["מתה", "לא", "זכה", "הבעל", "בדברים", "הללו"]) ∧
    (husbandGets false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 25).take 8 = ["משום", "רבי", "נתן", "אמרו", "זכה", "הבעל", "בדברים", "הללו"]) ∧
    (husbandGets true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FruitGarmentsAndVesselsOfTheDeadWife
