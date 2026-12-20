import VerifiedTalmud.Catalog
/-! 20a:13. For Ulla’s vegetables and Rabbi Aḥa bar Ḥanina’s concern for the dead use the passage’s hot versus cooler comparison. Hold the threatened interval and any available alternative fixed. Fix the vulnerable interval in the hot setting. Let availability of hot water and availability of other people to attend to burial vary separately in the proposed explanations. -/
namespace Talmud.TheLocalBenefitOfAnExtraDay
open Catalog

def words : List String := ["אי", "הכי", "מאי", "שנא", "לדידן", "אפילו", "לדידהו", "נמי", "לדידן", "חביל", "לן", "עלמא", "לדידהו", "לא", "חביל", "להו", "עלמא"]
def context20ap9 : List String := ["מאי", "טיבותא", "עולא", "אמר", "משום", "ירקיא", "רבי", "אחא", "בר", "חנינא", "אמר", "משום", "מתיא"]
def context20ap11 : List String := ["ולמ\"ד", "משום", "ירקיא", "לעבריה", "משום", "מתיא", "אלא", "איכא", "בינייהו", "יו\"ט", "הסמוך", "לשבת", "בין", "מלפניה", "בין", "מלאחריה", "מ\"ד", "משום", "ירקיא", "מעברינן", "ומאן", "דאמר", "משום", "מתיא", "אפשר", "בעממי"]
def context20ap12 : List String := ["ולמ\"ד", "משום", "מתיא", "לעבריה", "משום", "ירקיא", "אפשר", "בחמימי"]


def benefit (hot exposed alternative : Bool) := hot && exposed && !alternative

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context20ap9.drop 2).take 4 = ["עולא", "אמר", "משום", "ירקיא"]) else
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((context20ap9.drop 6).take 7 = ["רבי", "אחא", "בר", "חנינא", "אמר", "משום", "מתיא"]) else
  false

theorem differentClimate (e a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 8).take 9 = ["לדידן", "חביל", "לן", "עלמא", "לדידהו", "לא", "חביל", "להו", "עלמא"]) ∧
    (benefit true e a ≠ benefit false e a ↔ e = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem alternativeRemedies (water helpers : Bool) :
    ((context20ap11.drop 24).take 2 = ["אפשר", "בעממי"] ∧
     (context20ap12.drop 6).take 2 = ["אפשר", "בחמימי"] ∧
     (words.drop 2).take 6 = ["מאי", "שנא", "לדידן", "אפילו", "לדידהו", "נמי"]) ∧
    (benefit true true water ≠ benefit true true helpers ↔ water ≠ helpers) := by
  refine ⟨by decide, ?_⟩
  cases water <;> cases helpers <;> decide

end Talmud.TheLocalBenefitOfAnExtraDay
