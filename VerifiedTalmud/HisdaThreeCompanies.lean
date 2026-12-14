import VerifiedTalmud.Catalog
/-! 50a:22–23. For Rav Ḥisda’s qualification on Rav Huna’s three groups, assume distinct groups with at least three each. At the minimum total all three sizes are forced. One person comes from each qualified group. Six people total remain only at the minimum sizes. -/
namespace Talmud.HisdaThreeCompanies
open Catalog

def paragraph22 : List String := ["ל\"א", "אמר", "רבי", "אבא", "אמר", "שמואל", "הכי", "קתני", "ג'", "שישבו", "לאכול", "כאחת", "אע\"פ", "שכל", "אחד", "ואחד", "אוכל", "מככרו", "אינן", "רשאין", "ליחלק", "אי", "נמי", "כי", "הא", "דרב", "הונא", "דאמר", "רב", "הונא", "ג'", "שבאו", "מג'", "חבורות", "אינן", "רשאין", "ליחלק"]
def paragraph23 : List String := ["אמר", "רב", "חסדא", "והוא", "שבאו", "מג'", "חבורות", "של", "ג'", "בני", "אדם"]

def words : List String := paragraph22 ++ paragraph23
def qualifying (a b c : Nat) := 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 3).take 1 = ["אבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rav-huna» then decide ((words.drop 26).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 39).take 1 = ["חסדא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 30).take 7 = ["ג'", "שבאו", "מג'", "חבורות", "אינן", "רשאין", "ליחלק"] ∧
     (words.drop 37).take 11 = ["אמר", "רב", "חסדא", "והוא", "שבאו", "מג'", "חבורות", "של", "ג'", "בני", "אדם"]) ∧
    (qualifying a b c → (9 ≤ a+b+c ∧ (a+b+c = 9 ↔ a = 3 ∧ b = 3 ∧ c = 3))) := by
  refine ⟨by decide, ?_⟩
  unfold qualifying
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 40).take 8 = ["והוא", "שבאו", "מג'", "חבורות", "של", "ג'", "בני", "אדם"]) ∧
    (qualifying a b c → ((a-1)+(b-1)+(c-1) = 6 ↔ a+b+c = 9)) := by
  refine ⟨by decide, ?_⟩
  unfold qualifying
  omega

end Talmud.HisdaThreeCompanies
