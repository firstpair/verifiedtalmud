import VerifiedTalmud.Catalog
/-! 4b:4–8. Model the two rival comparisons as minimum counts. The result describes their disagreement before the textual derivation is completed. The external altar comparison permits one. The rival comparison emphasizes the sin offering and its four corners. -/
namespace Talmud.OutsideAltarOrFourCorners
open Catalog

def paragraph4 : List String := ["ב\"ה", "דתניא", "(ויקרא", "ד,", "כ)", "וכפר", "(ויקרא", "ד,", "כו)", "וכפר", "(ויקרא", "ד,", "לא)", "וכפר", "מפני", "הדין"]
def paragraph5 : List String := ["והלא", "דין", "הוא", "נאמר", "דמים", "למטה", "ונאמר", "דמים", "למעלה", "מה", "דמים", "האמורים", "למטה", "שנתנן", "במתנה", "אחת", "כיפר", "אף", "דמים", "האמורים", "למעלה", "שנתנן", "במתנה", "אחת", "כיפר"]
def paragraph6 : List String := ["או", "כלך", "לדרך", "זו", "נאמר", "דמים", "בחוץ", "ונאמר", "דמים", "בפנים", "מה", "דמים", "האמורים", "בפנים", "חיסר", "אחת", "ממתנות", "לא", "עשה", "ולא", "כלום", "אף", "דמים", "האמורים", "בחוץ", "חיסר", "אחת", "ממתנות", "לא", "עשה", "כלום"]
def paragraph7 : List String := ["נראה", "למי", "דומה", "דנין", "חוץ", "מחוץ", "ואין", "דנין", "חוץ", "מפנים"]
def paragraph8 : List String := ["או", "כלך", "לדרך", "זו", "דנין", "חטאת", "וד'", "קרנות", "מחטאת", "וארבע", "קרנות", "ואל", "יוכיח", "זה", "שאין", "חטאת", "וד'", "קרנות"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev sufficient (sameAltar : Bool) (count : Nat) := if sameAltar then 1 ≤ count else 4 ≤ count

theorem textualCase (n : Nat) :
    ((words.drop 0).take 2 = ["ב\"ה", "דתניא"] ∧
     (words.drop 29).take 4 = ["שנתנן", "במתנה", "אחת", "כיפר"] ∧
     (words.drop 55).take 7 = ["חיסר", "אחת", "ממתנות", "לא", "עשה", "ולא", "כלום"]) ∧
    (sufficient true n ∧ ¬ sufficient false n ↔ 1 ≤ n ∧ n < 4) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient]

theorem consequence  :
    ((words.drop 75).take 7 = ["דנין", "חוץ", "מחוץ", "ואין", "דנין", "חוץ", "מפנים"] ∧
     (words.drop 86).take 7 = ["דנין", "חטאת", "וד'", "קרנות", "מחטאת", "וארבע", "קרנות"]) ∧
    (sufficient true 1 ∧ ¬ sufficient false 1 ∧ sufficient false 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OutsideAltarOrFourCorners
