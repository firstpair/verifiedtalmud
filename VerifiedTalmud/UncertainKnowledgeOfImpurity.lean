import VerifiedTalmud.Catalog
/-! 19a:8–9. The first flag marks the laws of impurity, where the verse says “and it was concealed from him”; the second that the knowledge was uncertain. Elsewhere “if his sin is made known to him” requires certain knowledge. Authority 0 is Rebbi, 1 Rabbi Yishmael, 2 the view that requires knowledge at the start. Assigning the baraita to Rabbi Yishmael shows that he too does not require it. -/
namespace Talmud.UncertainKnowledgeOfImpurity
open Catalog

def paragraph8 : List String := ["מאי", "טעמא", "הכא", "גבי", "טומאה", "כתיב", "(ויקרא", "ה,", "ב)", "ונעלם", "ממנו", "והוא", "טמא", "ידיעה", "דאית", "בה", "נמי", "ספק", "חייב", "קרא", "אבל", "בכל", "התורה", "כולה", "כתיב", "(ויקרא", "ד,", "כג)", "או", "הודע", "אליו", "חטאתו", "אי", "אית", "ליה", "ידיעה", "הוא", "דמחייב"]
def paragraph9 : List String := ["אלא", "לר\"ל", "קשיא", "אדמוקים", "לה", "כר'", "ישמעאל", "לוקמה", "כרבי", "הא", "קמ\"ל", "דר'", "ישמעאל", "נמי", "לא", "בעי", "ידיעה", "בתחלה"]

def words : List String := paragraph8 ++ paragraph9
abbrev liableWithDoubt (impurityCase uncertainKnowledge : Bool) : Bool := impurityCase || !uncertainKnowledge
abbrev needsInitialKnowledge (authority : Nat) : Bool := decide (authority ≥ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 49).take 3 = ["דר'", "ישמעאל", "נמי"]) else
  if p = «rabi» then decide ((words.drop 45).take 2 = ["לוקמה", "כרבי"]) else
  false

theorem textualCase (c u : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 5 = ["ידיעה", "דאית", "בה", "נמי", "ספק"]) ∧
    (liableWithDoubt true u = true ∧ (liableWithDoubt c true = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 52).take 4 = ["לא", "בעי", "ידיעה", "בתחלה"]) ∧
    (needsInitialKnowledge 0 = false ∧ needsInitialKnowledge 1 = false ∧ needsInitialKnowledge 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncertainKnowledgeOfImpurity
