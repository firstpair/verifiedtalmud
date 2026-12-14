import VerifiedTalmud.Catalog
/-! 76b:3–4. The flags mark loving and honoring his wife and marrying off his children near maturity. The baraita lists both among the conditions. Loving one’s neighbors, bringing one’s relatives close, marrying one’s sister’s daughter, and lending a sela to the poor in his need: four. -/
namespace Talmud.MarryingChildrenNearMaturity
open Catalog

def paragraph3 : List String := ["מיתיבי", "האוהב", "את", "אשתו", "כגופו", "והמכבדה", "יותר", "מגופו", "והמדריך", "בניו", "ובנותיו", "בדרך", "ישרה", "והמשיאן", "סמוך", "לפירקן", "עליו", "הכתוב", "אומר", "(איוב", "ה,", "כד)", "וידעת", "כי", "שלום", "אהלך", "ופקדת", "נוך", "ולא", "תחטא", "סמוך", "לפירקן", "שאני"]
def paragraph4 : List String := ["תנו", "רבנן", "האוהב", "את", "שכיניו", "והמקרב", "את", "קרוביו", "והנושא", "את", "בת", "אחותו", "והמלוה", "סלע", "לעני", "בשעת", "דוחקו", "עליו", "הכתוב", "אומר", "(ישעיהו", "נח,", "ט)", "אז", "תקרא", "וה'", "יענה"]

def words : List String := paragraph3 ++ paragraph4
abbrev promisedPeace (lovesWife marriesThemYoung : Bool) : Bool := lovesWife && marriesThemYoung
abbrev deeds (neighbors relatives niece loan : Nat) : Nat := neighbors + relatives + niece + loan

theorem textualCase (l m : Bool) :
    ((words.drop 13).take 3 = ["והמשיאן", "סמוך", "לפירקן"]) ∧
    (promisedPeace l m = true ↔ l = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

theorem consequence (a b c d : Nat) :
    ((words.drop 35).take 6 = ["האוהב", "את", "שכיניו", "והמקרב", "את", "קרוביו"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → deeds a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold deeds
  omega

end Talmud.MarryingChildrenNearMaturity
