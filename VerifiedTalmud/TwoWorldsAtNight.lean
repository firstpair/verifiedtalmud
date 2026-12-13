import VerifiedTalmud.Catalog
/-! 2b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoWorldsAtNight
open Catalog

def words : List String := ["מיתיבי", "(תהלים", "קלט,", "יא)", "ואומר", "אך", "חשך", "ישופני", "ולילה", "אור", "בעדני", "אלמא", "אור", "יממא", "הוא", "התם", "הכי", "קאמר", "דוד", "אני", "אמרתי", "אך", "חשך", "ישופני", "לעוה\"ב", "שהוא", "דומה", "ליום", "עכשיו", "העולם", "הזה", "שהוא", "דומה", "ללילה", "אור", "בעדני"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «king-david» then atWords ["דוד"] else
  []

theorem quotation :
    witness «king-david» = [18] ∧
    atWords ["אך", "חשך", "ישופני"] = [5, 21] ∧
    atWords ["אור", "בעדני"] = [9, 34] := by decide

theorem worlds :
    witness «king-david» = [18] ∧
    atWords ["שהוא", "דומה"] = [25, 31] ∧
    atWords ["לעוה\"ב", "שהוא", "דומה", "ליום"] = [24] ∧
    atWords ["העולם", "הזה", "שהוא", "דומה", "ללילה"] = [29] := by decide

end Talmud.TwoWorldsAtNight
