import VerifiedTalmud.Catalog
/-! 131b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TreeGifts
open Catalog

def words : List String := ["שנים", "שבאילן", "השכחה", "והפאה", "דכתיב", "(דברים", "כד,", "כ)", "כי", "תחבוט", "זיתך", "לא", "תפאר", "אחריך", "ותנא", "דבי", "ר'", "ישמעאל", "שלא", "תטול", "תפארתו", "ממנו", "אחריך", "זה", "שכחה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yishmael-b-elisha» then atWords ["ישמעאל"] else
  []

theorem premise :
    witness «rabbi-yishmael-b-elisha» = [17] ∧
    atWords ["שנים", "שבאילן", "השכחה", "והפאה"] = [0] ∧
    atWords ["כי", "תחבוט", "זיתך"] = [8] := by decide

theorem analysis :
    witness «rabbi-yishmael-b-elisha» = [17] ∧
    atWords ["שלא", "תטול", "תפארתו", "ממנו"] = [18] ∧
    atWords ["אחריך", "זה", "שכחה"] = [22] := by decide

end Talmud.TreeGifts
