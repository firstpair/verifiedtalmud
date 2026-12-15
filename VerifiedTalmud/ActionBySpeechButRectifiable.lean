import VerifiedTalmud.Catalog
/-! 4b:1–3. The first flag says he performed an action by his speech, the second that the prohibition is rectifiable by a positive mitzva. Substitution is an action by speech, and it cannot be undone, so he is flogged. Rabbi Yosei son of Rabbi Ḥanina extends the rule to one who separates teruma before first fruits. Rabbi Avin: that prohibition is rectified by the positive mitzva “from all your tithes you shall separate”, so though the speech is an action there are no lashes. Rabbi Avin is the catalog’s main entry for him. -/
namespace Talmud.ActionBySpeechButRectifiable
open Catalog

def paragraph1 : List String := ["אפטורא", "קאי", "והכי", "קאמר", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו", "משום", "רבי", "יוסי", "ברבי", "חנינא", "אמרו", "אף", "המקדים", "תרומה", "לביכורים"]
def paragraph2 : List String := ["ומאי", "שנא", "מימר", "דלקי", "משום", "דבדיבורו", "עשה", "מעשה", "מקדים", "תרומה", "לביכורים", "נמי", "לילקי", "משום", "דבדיבורו", "עשה", "מעשה"]
def paragraph3 : List String := ["א\"ר", "אבין", "שאני", "התם", "דלאו", "שניתק", "לעשה", "הוא", "דכתיב", "(במדבר", "יח,", "כח)", "מכל", "מעשרותיכם", "תרימו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev flogged (actionBySpeech rectifiable : Bool) : Bool := actionBySpeech && !rectifiable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 12).take 4 = ["רבי", "יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 39).take 1 = ["אבין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 25).take 4 = ["משום", "דבדיבורו", "עשה", "מעשה"]) ∧
    (flogged true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 42).take 4 = ["דלאו", "שניתק", "לעשה", "הוא"]) ∧
    (flogged true true = false ∧ flogged false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ActionBySpeechButRectifiable
