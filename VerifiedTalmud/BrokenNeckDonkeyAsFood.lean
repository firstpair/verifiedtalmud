import VerifiedTalmud.Catalog
/-! 10a:4–5. It should have said that Rabbi Shimon concedes the firstborn donkey contracts food impurity. The first flag is that benefit is permitted; the second that he intended it as food. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. The case is where he did not intend it as food, so it is not susceptible. -/
namespace Talmud.BrokenNeckDonkeyAsFood
open Catalog

def paragraph4 : List String := ["ואם", "איתא", "דלאחר", "עריפה", "שרי", "רבי", "שמעון", "ליתני", "ומודה", "רבי", "שמעון", "בפטר", "חמור", "ובשר", "בחלב", "שמטמאין", "טומאת", "אוכלין"]
def paragraph5 : List String := ["אי", "דחשיב", "עליה", "הכי", "נמי", "הכא", "במאי", "עסקינן", "דלא", "חשיב", "עליה"]

def words : List String := paragraph4 ++ paragraph5
abbrev foodImpurity (permitted intended : Bool) := permitted && intended

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 3 = ["ומודה", "רבי", "שמעון"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 10 = ["ומודה", "רבי", "שמעון", "בפטר", "חמור", "ובשר", "בחלב", "שמטמאין", "טומאת", "אוכלין"]) ∧
    (foodImpurity true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 6 = ["הכא", "במאי", "עסקינן", "דלא", "חשיב", "עליה"]) ∧
    (foodImpurity p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BrokenNeckDonkeyAsFood
