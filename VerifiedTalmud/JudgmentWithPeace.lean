import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6b:5–6. Rabbi Meir refers the word to Judah, who asked what profit there was in killing their brother. Rabbi Yehoshua ben Korḥa calls mediation a mitzva because it joins judgment and peace. -/
namespace Talmud.JudgmentWithPeace
open Catalog

def paragraph5 : List String := ["רבי", "מאיר", "אומר", "לא", "נאמר", "בוצע", "אלא", "כנגד", "יהודה", "שנאמר", "(בראשית", "לז,", "כו)", "ויאמר", "יהודה", "אל", "אחיו", "מה", "בצע", "כי", "נהרוג", "את", "אחינו", "וכל", "המברך", "את", "יהודה", "הרי", "זה", "מנאץ", "ועל", "זה", "נאמר", "ובוצע", "ברך", "נאץ", "ה'"]
def paragraph6 : List String := ["רבי", "יהושע", "בן", "קרחה", "אומר", "מצוה", "לבצוע", "שנאמר", "(זכריה", "ח,", "טז)", "אמת", "ומשפט", "שלום", "שפטו", "בשעריכם", "והלא", "במקום", "שיש", "משפט", "אין", "שלום", "ובמקום", "שיש", "שלום", "אין", "משפט", "אלא", "איזהו", "משפט", "שיש", "בו", "שלום", "הוי", "אומר", "זה", "ביצוע"]

def words : List String := paragraph5 ++ paragraph6
abbrev blasphemes (blessesJudah meirReading : Bool) := blessesJudah && meirReading
abbrev mediation (judgment peace : Bool) := judgment && peace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["רבי", "מאיר"]) else
  if p = «judah» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 37).take 4 = ["רבי", "יהושע", "בן", "קרחה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zechariah» then decide ((paragraph6.drop 8).take 3 = ["(זכריה", "ח,", "טז)"]) else
  false

theorem textualCase (b : Bool) :
    (participant «zechariah» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     inPassage «judah» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 3).take 6 = ["לא", "נאמר", "בוצע", "אלא", "כנגד", "יהודה"]) ∧
    (blasphemes b true = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (j p : Bool) :
    (participant «zechariah» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     inPassage «judah» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 65).take 9 = ["איזהו", "משפט", "שיש", "בו", "שלום", "הוי", "אומר", "זה", "ביצוע"]) ∧
    (mediation j p = true ↔ j = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases j <;> cases p <;> decide

end Talmud.JudgmentWithPeace
