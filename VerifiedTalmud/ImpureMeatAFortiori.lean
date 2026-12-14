import VerifiedTalmud.Catalog
/-! 24a:9–11. The flags record whether the phrase is needed to give the case its own negative commandment and whether the prohibition has another source. One is not flogged for a general negative, so the phrase may be needed for itself unless another source exists. The number is a stringency level: one for second tithe, two for consecrated meat. The Torah forbids eating tithe in impurity, so the more stringent consecrated meat is forbidden a fortiori, freeing the verse for a general rule. -/
namespace Talmud.ImpureMeatAFortiori
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "ואימא", "ליחודי", "ליה", "לאו", "לגופיה", "הוא", "דאתא", "דאי", "מדרבי", "אלעזר", "אין", "לוקין", "על", "לאו", "שבכללות"]
def paragraph10 : List String := ["אלא", "אמר", "רב", "פפא", "מהכא", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "באש", "ישרף", "שאין", "תלמוד", "לומר", "לא", "יאכל", "מה", "תלמוד", "לומר", "לא", "יאכל"]
def paragraph11 : List String := ["אם", "אינו", "ענין", "לגופו", "דהא", "נפקא", "ליה", "מקל", "וחומר", "ממעשר", "הקל", "ומה", "מעשר", "הקל", "אמרה", "תורה", "(דברים", "כו,", "יד)", "לא", "בערתי", "ממנו", "בטמא", "בשר", "קדש", "חמור", "לא", "כל", "שכן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev stringency (consecrated : Bool) : Nat := if consecrated then 2 else 1
abbrev forbiddenWhenImpure (level : Nat) : Bool := decide (1 ≤ level)
abbrev freeForDerivation (neededForOwnLav otherSource : Bool) := !neededForOwnLav || otherSource

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 4).take 1 = ["לאביי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 6 = ["ליחודי", "ליה", "לאו", "לגופיה", "הוא", "דאתא"]) ∧
    (freeForDerivation true o = o ∧ freeForDerivation false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 70).take 6 = ["בשר", "קדש", "חמור", "לא", "כל", "שכן"]) ∧
    (stringency false < stringency true ∧ forbiddenWhenImpure (stringency false) = true ∧ forbiddenWhenImpure (stringency true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureMeatAFortiori
