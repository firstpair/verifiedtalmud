import VerifiedTalmud.Catalog
/-! 4a:9. The flags mark that the leaven is the lessor’s and that the renter is responsible. The lessor searches because the leaven is his. The flags mark a rented house used as a dwelling. The renter must put up the mezuza, so duties of the dwelling fall on the renter. -/
namespace Talmud.WhoSearchesARentedHouse
open Catalog

def words : List String := ["בעו", "מיניה", "מרב", "נחמן", "בר", "יצחק", "המשכיר", "בית", "לחברו", "בארבעה", "עשר", "על", "מי", "לבדוק", "על", "המשכיר", "לבדוק", "דחמירא", "דידיה", "הוא", "או", "דלמא", "על", "השוכר", "לבדוק", "דאיסורא", "ברשותיה", "קאי", "ת\"ש", "המשכיר", "בית", "לחברו", "על", "השוכר", "לעשות", "לו", "מזוזה"]

abbrev lessorSearches (ownsLeaven renterResponsible : Bool) : Bool := ownsLeaven && !renterResponsible
abbrev mezuzaOnRenter (rented dwelling : Bool) : Bool := rented && dwelling

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 3).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (o r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 14).take 6 = ["על", "המשכיר", "לבדוק", "דחמירא", "דידיה", "הוא"]) ∧
    (lessorSearches o r = true → o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

theorem consequence (r d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 32).take 5 = ["על", "השוכר", "לעשות", "לו", "מזוזה"]) ∧
    (mezuzaOnRenter r d = true → r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.WhoSearchesARentedHouse
