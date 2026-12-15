import VerifiedTalmud.Catalog
/-! 20b:7. The first flag marks that her meal-offering was brought, the second that she drank. Until the meal-offering is brought, the waters do not examine her. The flags are as before. Rabbi Shimon (ר״ש, taken to be Rabbi Shimon bar Yoḥai) has the meal-offering brought before she drinks, so the waters take effect as she drinks. -/
namespace Talmud.MealOfferingBeforeTheWaters
open Catalog

def words : List String := ["אינה", "מספקת", "לשתות", "עד", "שפניה", "[כו']", "מני", "ר\"ש", "היא", "דאמר", "מקריב", "את", "מנחתה", "ואח\"כ", "משקה", "דכמה", "דלא", "קרבה", "מנחתה", "לא", "בדקי", "לה", "מיא", "דכתיב", "(במדבר", "ה,", "טו)", "מנחת", "זכרון", "מזכרת", "עון"]

abbrev tests (offeringBrought drank : Bool) : Bool := offeringBrought && drank

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 3 = ["מני", "ר\"ש", "היא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 4 = ["לא", "בדקי", "לה", "מיא"]) ∧
    (tests false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 3 = ["מקריב", "את", "מנחתה"]) ∧
    (tests true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MealOfferingBeforeTheWaters
