import VerifiedTalmud.Catalog
/-! 99b:12–14. Count the thanks offering and the burnt offering as one each, the firstborn, tithe and Paschal offering as three, and the sin and guilt offerings as two. The teaching is cited from Rabbi Shimon by an abbreviation. The last list has five items, added to the seven kinds of animal offering. -/
namespace Talmud.MournerBringsNoOffering
open Catalog

def paragraph12 : List String := ["והתניא", "ר\"ש", "אומר", "שלמים", "כשהוא", "שלם", "מביא", "ואינו", "מביא", "כשהוא", "אונן", "מנין", "לרבות", "את", "התודה", "מרבה", "אני", "את", "התודה", "שכן", "נאכלת", "בשמחה", "כשלמים"]
def paragraph13 : List String := ["מנין", "לרבות", "את", "העולה", "מרבה", "אני", "את", "העולה", "שכן", "באה", "בנדר", "ובנדבה", "כשלמים", "מנין", "לרבות", "[בכור", "ומעשר", "ופסח", "מרבה", "אני]", "בכור", "ומעשר", "ופסח", "שכן", "אינן", "באין", "על", "חטא", "מנין", "לרבות", "חטאת", "ואשם", "ת\"ל", "זבח"]
def paragraph14 : List String := ["מנין", "לרבות", "העופות", "והמנחות", "והיין", "והעצים", "והלבונה", "ת\"ל", "שלמים", "קרבנו", "כל", "קרבנות", "שהוא", "מביא", "כשהוא", "שלם", "מביא", "ואינו", "מביא", "כשהוא", "אונן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14


theorem textualCase (t o f s : Nat) :
    ((words.drop 43).take 8 = ["בכור", "ומעשר", "ופסח", "שכן", "אינן", "באין", "על", "חטא"]) ∧
    (t = 1 → o = 1 → f = 3 → s = 2 → t + o + f + s = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (animals others : Nat) :
    ((words.drop 59).take 5 = ["העופות", "והמנחות", "והיין", "והעצים", "והלבונה"]) ∧
    (animals = 7 → others = 5 → animals + others = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MournerBringsNoOffering
