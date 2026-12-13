import VerifiedTalmud.Catalog
/-! 45a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.YosefCountsAuthorities
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "רבותא", "למחשב", "גברי", "הא", "רב", "ושמואל", "בבבל", "ורבי", "יהושע", "בן", "לוי", "ובר", "קפרא", "בארץ", "ישראל", "ואמרי", "לה", "חלופי", "בר", "קפרא", "ועיילי", "זקני", "דרום", "דאמרי", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "כשר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yosef-b-chiyya» then atWords ["רב", "יוסף"] else
  if p = «rav» then atWords ["רב", "ושמואל"] else
  if p = «shmuel-(amora)» then atWords ["ושמואל"] else
  if p = «rabbi-yehoshua-b-levi» then atWords ["יהושע", "בן", "לוי"] else
  if p = «bar-kappara» then atWords ["קפרא"] else
  []

theorem premise :
    witness «rav-yosef-b-chiyya» = [1] ∧
    witness «rav» = [7] ∧
    witness «shmuel-(amora)» = [8] ∧
    witness «rabbi-yehoshua-b-levi» = [11] ∧
    witness «bar-kappara» = [15, 22] ∧
    atWords ["רבותא", "למחשב", "גברי"] = [3] ∧
    atWords ["רב", "ושמואל", "בבבל"] = [7] ∧
    atWords ["ובר", "קפרא", "בארץ", "ישראל"] = [14] := by decide

theorem analysis :
    witness «rav-yosef-b-chiyya» = [1] ∧
    witness «bar-kappara» = [15, 22] ∧
    atWords ["ואמרי", "לה", "חלופי", "בר", "קפרא"] = [18] ∧
    atWords ["ועיילי", "זקני", "דרום"] = [23] := by decide

end Talmud.YosefCountsAuthorities
