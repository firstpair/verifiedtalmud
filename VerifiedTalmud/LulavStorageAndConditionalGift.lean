import VerifiedTalmud.Catalog
/-! 42b:8. For the Temple practice on a first festival day falling on Shabbat, the attendants arrange the general collection on the platform and the elders use the chamber. Assume the declaration transfers title to whoever receives the lulav. Then ownership is secured even when the recipient is not the depositor. No claim about safe distribution follows. -/
namespace Talmud.LulavStorageAndConditionalGift
open Catalog

def words : List String := ["מצות", "לולב", "כיצד", "(בשבת)", "יום", "טוב", "הראשון", "של", "חג", "שחל", "להיות", "בשבת", "מוליכין", "את", "לולביהן", "להר", "הבית", "והחזנין", "מקבלין", "מהן", "וסודרין", "אותן", "על", "גבי", "איצטבא", "והזקנים", "מניחין", "את", "שלהן", "בלשכה", "ומלמדין", "אותם", "לומר", "כל", "מי", "שמגיע", "לולבי", "לידו", "הרי", "הוא", "לו", "במתנה"]

inductive Store where
  | platform | chamber
  deriving DecidableEq
def store (elder : Bool) := if elder then Store.chamber else .platform
def owns (original gift : Bool) := original || gift

theorem textualCase (a b : Bool) :
    ((words.drop 20).take 10 = ["וסודרין", "אותן", "על", "גבי", "איצטבא", "והזקנים", "מניחין", "את", "שלהן", "בלשכה"]) ∧
    (store a = store b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (r : Bool) :
    ((words.drop 33).take 9 = ["כל", "מי", "שמגיע", "לולבי", "לידו", "הרי", "הוא", "לו", "במתנה"]) ∧
    (owns r true = true ∧ (owns r false = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LulavStorageAndConditionalGift
