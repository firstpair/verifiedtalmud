import VerifiedTalmud.Catalog
/-! 37b:2–4. The first flag marks an uncertain mamzer, the second that the reading follows Abaye; on Abaye’s reading the uncertain one is treated as certain, while Rava reads “zima” as “what is this?” and keeps the uncertainty. Rabbi Eliezer ben Yaakov is left unnamed because the catalog’s two entries for him cannot yet be told apart. The first flag marks unknown fathers, the second a father who may marry his daughter; together they fill the land with lewdness. -/
namespace Talmud.UncertainMamzerAsDefinite
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דכל", "ספיקא", "לר'", "אליעזר", "בן", "יעקב", "כודאי", "משוי", "ליה"]
def paragraph3 : List String := ["דתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "הרי", "שבא", "על", "נשים", "הרבה", "ואין", "יודע", "על", "איזהו", "מהן", "בא", "וכן", "היא", "שבאו", "עליה", "אנשים", "הרבה", "ואינה", "יודעת", "מאיזה", "מהן", "קבלה", "נמצא", "אב", "נושא", "את", "בתו", "ואח", "נושא", "את", "אחותו", "ונתמלא", "כל", "העולם", "כולו", "ממזרין", "ועל", "זה", "נאמר", "(ויקרא", "יט,", "כט)", "ומלאה", "הארץ", "זמה"]
def paragraph4 : List String := ["ורבא", "אמר", "לך", "הכי", "קאמר", "זו", "מה", "היא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev treatedAsMamzer (uncertain followsAbaye : Bool) := uncertain && followsAbaye
abbrev landFilledWithLewdness (unknownFathers fatherMarriesDaughter : Bool) := unknownFathers && fatherMarriesDaughter

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "מנא"]) else
  if p = «rava» then decide ((words.drop 65).take 3 = ["ורבא", "אמר", "לך"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 9 = ["דכל", "ספיקא", "לר'", "אליעזר", "בן", "יעקב", "כודאי", "משוי", "ליה"]) ∧
    (treatedAsMamzer true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 9 = ["נמצא", "אב", "נושא", "את", "בתו", "ואח", "נושא", "את", "אחותו"]) ∧
    (landFilledWithLewdness true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.UncertainMamzerAsDefinite
