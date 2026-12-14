import VerifiedTalmud.Catalog
/-! 23a:14–16. The second flag marks sacrificial matter, where it does. Rabbi Shimon exempts, so outside sacrificial matter the second prohibition does not take hold. -/
namespace Talmud.ProhibitionUponProhibition
open Catalog

def paragraph14 : List String := ["אכל", "אחד", "את", "הראשונה", "כו':", "אמר", "ליה", "רבא", "לרב", "נחמן", "ומי", "אמר", "ר\"ש", "איסור", "חל", "איסור"]
def paragraph15 : List String := ["והא", "תניא", "רבי", "שמעון", "אומר", "האוכל", "נבלה", "ביום", "הכיפורים", "פטור"]
def paragraph16 : List String := ["אמר", "רב", "ששת", "בריה", "דרב", "אידי", "כגון", "דאכל", "כוליא", "בחלבה", "וכוליא", "בחלבה", "נמי", "הא", "קאי", "עלה", "באיסור", "עולין", "היכי", "אתי", "איסור", "נותר", "חייל", "עלה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev takesEffect (onExisting sacred : Bool) := !onExisting || sacred

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 3 = ["רבא", "לרב", "נחמן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 2 = ["לרב", "נחמן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 4 = ["רבי", "שמעון", "אומר", "האוכל"]) else
  if p = «rav-sheshet-b-rav-idi» then decide ((words.drop 28).take 4 = ["ששת", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-sheshet-b-rav-idi» = true ∧
     (words.drop 13).take 3 = ["איסור", "חל", "איסור"]) ∧
    (takesEffect true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-sheshet-b-rav-idi» = true ∧
     (words.drop 21).take 5 = ["האוכל", "נבלה", "ביום", "הכיפורים", "פטור"]) ∧
    (takesEffect e false = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ProhibitionUponProhibition
