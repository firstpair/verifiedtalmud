import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 41a:8–10. The flags mark the view of Shmuel’s father and an explicit condition that payment comes only from this field. Rabbi Yoḥanan says he does not collect from other property; Shmuel’s father says he does, unless that condition was made, as Rav Naḥman bar Yitzḥak explains. The flags mark that the river flooded the field and that he said “you shall have payment only from this”. Without that clause he collects from other property; with it he does not. -/
namespace Talmud.FloodedSecuredFieldAndOtherProperty
open Catalog

def paragraph8 : List String := ["איתמר", "העושה", "שדהו", "אפותיקי", "לאחרים", "ושטפה", "נהר", "אמי", "שפיר", "נאה", "א\"ר", "יוחנן", "אינו", "גובה", "משאר", "נכסים", "ואבוה", "דשמואל", "אמר", "גובה", "משאר", "נכסים"]
def paragraph9 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "משום", "דאמי", "שפיר", "נאה", "הוא", "אומר", "שמעתא", "דלא", "שפירן", "תתרגם", "שמעתיה", "דא\"ל", "לא", "יהא", "לך", "פרעון", "אלא", "מזו"]
def paragraph10 : List String := ["תניא", "נמי", "הכי", "העושה", "שדהו", "אפותיקי", "לאחר", "ושטפה", "נהר", "גובה", "משאר", "נכסים", "ואם", "אמר", "לו", "לא", "יהא", "לך", "פרעון", "אלא", "מזו", "אינו", "גובה", "משאר", "נכסים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev collectsElsewhere (fatherOfShmuelView onlyFromThis : Bool) : Bool := fatherOfShmuelView && !onlyFromThis
abbrev baraitaCollects (fieldFlooded onlyFromThis : Bool) : Bool := fieldFlooded && !onlyFromThis

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 16).take 2 = ["ואבוה", "דשמואל"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 23).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ami-shappir-nae» then decide ((paragraph8.drop 7).take 3 = ["אמי", "שפיר", "נאה"]) else
  if p = «shmuel-(amora)» then decide ((paragraph8.drop 17).take 1 = ["דשמואל"]) else
  false

theorem textualCase (f o : Bool) :
    (participant «ami-shappir-nae» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 16).take 6 = ["ואבוה", "דשמואל", "אמר", "גובה", "משאר", "נכסים"]) ∧
    (collectsElsewhere f o = true ↔ f = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem consequence (f o : Bool) :
    (participant «ami-shappir-nae» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 57).take 13 = ["ואם", "אמר", "לו", "לא", "יהא", "לך", "פרעון", "אלא", "מזו", "אינו", "גובה", "משאר", "נכסים"]) ∧
    (baraitaCollects f o = true ↔ f = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.FloodedSecuredFieldAndOtherProperty
