import VerifiedTalmud.Catalog
/-! 8b:10. A true flag means pilgrims would come for the fruit of Ginosar. This is the outcome Rabbi Yitzḥak’s explanation is meant to exclude. -/
namespace Talmud.GinosarFruitMotive
open Catalog

def words : List String := ["א\"ר", "אבין", "בר", "רב", "אדא", "אמר", "ר'", "יצחק", "מפני", "מה", "אין", "פירות", "גינוסר", "בירושלים", "כדי", "שלא", "יהו", "עולי", "רגלים", "אומרים", "אלמלא", "לא", "עלינו", "אלא", "לאכול", "פירות", "גינוסר", "בירושלים", "דיינו", "נמצאת", "עלייה", "שלא", "לשמה"]

abbrev forItsOwnSake (fruit : Bool) := !fruit

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((words.drop 1).take 4 = ["אבין", "בר", "רב", "אדא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 7).take 1 = ["יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 6 = ["מפני", "מה", "אין", "פירות", "גינוסר", "בירושלים"]) ∧
    (forItsOwnSake f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 29).take 4 = ["נמצאת", "עלייה", "שלא", "לשמה"]) ∧
    (forItsOwnSake f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GinosarFruitMotive
