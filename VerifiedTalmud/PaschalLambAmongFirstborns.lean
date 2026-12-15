import VerifiedTalmud.Catalog
/-! 98a:12–13. The flags mark that the lamb is mixed with other offerings and that the animals have become blemished. They graze until blemished and only then are sold. The flags mark the mixture with firstborns and that the groups are of priests. Rabbi Shimon (ר״ש in the Mishnah, taken as Rabbi Shimon bar Yoḥai) lets priestly groups eat them all. -/
namespace Talmud.PaschalLambAmongFirstborns
open Catalog

def paragraph12 : List String := ["מתני׳", "הפסח", "שנתערב", "בזבחים", "כולן", "ירעו", "עד", "שיסתאבו", "וימכרו", "ויביא", "בדמי", "היפה", "שבהן", "ממין", "זה", "ובדמי", "היפה", "שבהן", "ממין", "זה", "[ויפסיד]", "המותר", "מביתו"]
def paragraph13 : List String := ["נתערב", "בבכורות", "ר\"ש", "אומר", "אם", "חבורות", "כהנים", "יאכלו:", "גמ׳"]

def words : List String := paragraph12 ++ paragraph13
abbrev maySell (mixedWithOfferings blemished : Bool) : Bool := mixedWithOfferings && blemished
abbrev priestsEatAll (mixedWithFirstborn priestlyGroups : Bool) : Bool := mixedWithFirstborn && priestlyGroups

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["כולן", "ירעו", "עד", "שיסתאבו"]) ∧
    (maySell m b = true → b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (m p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 3 = ["אם", "חבורות", "כהנים"]) ∧
    (priestsEatAll m p = true → p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.PaschalLambAmongFirstborns
