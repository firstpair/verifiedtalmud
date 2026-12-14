import VerifiedTalmud.Catalog
/-! 81b:10. Whether it is a vow of affliction or a matter between him and her; either way the husband may annul it. Flags: affliction, between them. From the baraita “I am removed from the Jews”: it is a matter between him and her, which he annuls. -/
namespace Talmud.VowFromMaritalRelations
open Catalog

def words : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "תשמיש", "המטה", "לרבנן", "עינוי", "נפש", "הוא", "או", "דברים", "שבינו", "לבינה", "אמר", "ליה", "תניתוה", "ונטולה", "אני", "מן", "היהודים"]

abbrev husbandMayAnnul (affliction betweenThem : Bool) : Bool := affliction || betweenThem

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["בעא", "מיניה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 7 = ["עינוי", "נפש", "הוא", "או", "דברים", "שבינו", "לבינה"]) ∧
    (husbandMayAnnul a true = true ∧ husbandMayAnnul true b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 5 = ["תניתוה", "ונטולה", "אני", "מן", "היהודים"]) ∧
    (husbandMayAnnul false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.VowFromMaritalRelations
