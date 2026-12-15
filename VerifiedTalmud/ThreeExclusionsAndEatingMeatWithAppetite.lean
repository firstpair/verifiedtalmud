import VerifiedTalmud.Catalog
/-! 84a:16–19. The list holds what each phrase excludes: a spring of water flowing liquids, a cistern of water gathered liquids, a gathering of water blood. The first flag says the meat was prepared, the second that he has an appetite for it. The Torah teaches proper conduct: meat with preparation and with appetite. -/
namespace Talmud.ThreeExclusionsAndEatingMeatWithAppetite
open Catalog

def paragraph16 : List String := ["תלתא", "מיעוטי", "כתיבי", "מעין", "מים", "ובור", "מים", "מקוה", "מים"]
def paragraph17 : List String := ["ת\"ר", "(ויקרא", "יז,", "יג)", "אשר", "יצוד", "אין", "לי", "אלא", "אשר", "יצוד", "נצודין", "ועומדין", "מאליהן", "מנין", "כגון", "אווזין", "ותרנגולים"]
def paragraph18 : List String := ["ת\"ל", "ציד", "מ\"מ", "א\"כ", "מה", "ת\"ל", "אשר", "יצוד", "למדה", "תורה", "דרך", "ארץ", "שלא", "יאכל", "אדם", "בשר", "אלא", "בהזמנה", "הזאת"]
def paragraph19 : List String := ["ת\"ר", "(דברים", "יב,", "כ)", "כי", "ירחיב", "ה'", "אלהיך", "את", "גבולך", "למדה", "תורה", "דרך", "ארץ", "שלא", "יאכל", "אדם", "בשר", "אלא", "לתאבון"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev exclusions : List String := ["flowing liquids", "gathered liquids", "blood"]
abbrev eatsMeat (prepared appetite : Bool) : Bool := prepared && appetite

theorem textualCase  :
    ((words.drop 0).take 9 = ["תלתא", "מיעוטי", "כתיבי", "מעין", "מים", "ובור", "מים", "מקוה", "מים"]) ∧
    (exclusions.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 60).take 6 = ["שלא", "יאכל", "אדם", "בשר", "אלא", "לתאבון"]) ∧
    (eatsMeat true a = a ∧ eatsMeat false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThreeExclusionsAndEatingMeatWithAppetite
