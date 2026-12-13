import VerifiedTalmud.Catalog
/-! 61a:10. In Rava’s citation, Rabbi Meir looks to ordinary food eaten in purity while the Sages look to tithing. The classifications agree exactly when the two practices coincide. Being classified under Rabbi Meir’s criterion but excluded under the Sages’ criterion identifies a person who tithes yet does not eat ordinary food in purity. -/
namespace Talmud.RavaOnTwoDefinitionsOfAmHaaretz
open Catalog

def words : List String := ["רבא", "אמר", "הכא", "בעם", "הארץ", "דר\"מ", "וטומאה", "וטהרה", "דרבנן", "דתניא", "איזהו", "ע\"ה", "כל", "שאינו", "אוכל", "חוליו", "בטהרה", "דברי", "ר\"מ", "וחכ\"א", "כל", "שאינו", "מעשר", "פירותיו"]

def meir (purity : Bool) := !purity
def sages (tithes : Bool) := !tithes

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["דר\"מ"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 7 = ["כל", "שאינו", "אוכל", "חוליו", "בטהרה", "דברי", "ר\"מ"] ∧
     (words.drop 19).take 5 = ["וחכ\"א", "כל", "שאינו", "מעשר", "פירותיו"]) ∧
    (meir p = sages t ↔ p = t) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 4 = ["הכא", "בעם", "הארץ", "דר\"מ"] ∧
     (words.drop 12).take 7 = ["כל", "שאינו", "אוכל", "חוליו", "בטהרה", "דברי", "ר\"מ"] ∧
     (words.drop 20).take 4 = ["כל", "שאינו", "מעשר", "פירותיו"]) ∧
    ((meir p = true ∧ sages t = false) ↔ t = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.RavaOnTwoDefinitionsOfAmHaaretz
