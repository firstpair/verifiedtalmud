import VerifiedTalmud.Catalog
/-! 36b:2–4. The flags record a lenient opinion in the Land and an opinion of Beit Shammai against Beit Hillel. Rabbi Akiva against Rabbi Eliezer counts; Beit Shammai against Beit Hillel does not. The flags record whether the part is present while the fruit is attached and after it is picked. The caper bud is present only while attached. -/
namespace Talmud.GuardOfTheFruit
open Catalog

def paragraph2 : List String := ["רבי", "עקיבא", "במקום", "ר\"א", "עבדינן", "כותיה", "וב\"ש", "במקום", "ב\"ה", "אינה", "משנה"]
def paragraph3 : List String := ["ותיפוק", "ליה", "דנעשה", "שומר", "לפרי", "ורחמנא", "אמר", "(ויקרא", "יט,", "כג)", "וערלתם", "ערלתו", "את", "פריו", "את", "הטפל", "לפריו", "ומאי", "ניהו", "שומר", "לפרי"]
def paragraph4 : List String := ["אמר", "רבא", "היכא", "אמרינן", "דנעשה", "שומר", "לפרי", "היכא", "דאיתיה", "בין", "בתלוש", "בין", "במחובר", "הכא", "במחובר", "איתיה", "בתלוש", "ליתיה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev followedAbroad (lenientInTheLand shammaiAgainstHillel : Bool) := lenientInTheLand && !shammaiAgainstHillel
abbrev guardsFruit (whenAttached whenDetached : Bool) := whenAttached && whenDetached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["רבי", "עקיבא"]) else
  if p = «rava» then decide ((words.drop 32).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 2 = ["אינה", "משנה"]) ∧
    (followedAbroad l s = true ↔ l = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (a d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 6 = ["היכא", "דאיתיה", "בין", "בתלוש", "בין", "במחובר"]) ∧
    ((guardsFruit a d = true ↔ a = true ∧ d = true) ∧ guardsFruit true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.GuardOfTheFruit
