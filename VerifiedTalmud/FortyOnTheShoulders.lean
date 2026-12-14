import VerifiedTalmud.Catalog
/-! 81a:2–3. Count one animal and one set of loaves, as the suggestion before Rav Naḥman states. The retort speaks of forty on the shoulders, read here as forty lashes. The model records the number only. -/
namespace Talmud.FortyOnTheShoulders
open Catalog

def paragraph2 : List String := ["יתיב", "רבי", "יצחק", "בר", "שמואל", "בר", "מרתא", "קמיה", "דרב", "נחמן", "ויתיב", "וקאמר", "ולייתי", "בהמה", "ולחם", "ולימא", "אי", "הך", "דקיימא", "תמורה", "היא", "הא", "תודה", "והא", "לחמה", "ואי", "הך", "דקיימא", "תודה", "היא", "הא", "לחמה", "והא", "תהוי", "תמורה"]
def paragraph3 : List String := ["אמר", "ליה", "עני", "מרי", "ארבעין", "בכתפיה", "וכשר"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 2).take 5 = ["יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 1 = ["נחמן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 3 = ["ולייתי", "בהמה", "ולחם"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 39).take 3 = ["ארבעין", "בכתפיה", "וכשר"]) ∧
    (n = 40 → n = 4 * 10 ∧ 39 < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FortyOnTheShoulders
