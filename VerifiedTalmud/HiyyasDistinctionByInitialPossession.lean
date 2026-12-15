import VerifiedTalmud.Catalog
/-! 4b:15–16. Model the first answer by tracking the manner of taking alone. Hold concealment fixed and vary whether possession began lawfully. The first flag of each output now records lawful initial possession. Both distinctions can be recovered. -/
namespace Talmud.HiyyasDistinctionByInitialPossession
open Catalog

def paragraph15 : List String := ["גנב", "וגזלן", "דממונא", "הוא", "ליתני", "הא", "קתני", "ליה", "שומר", "חנם", "והשואל"]
def paragraph16 : List String := ["ורבי", "חייא", "נמי", "הא", "תנא", "ליה", "שומר", "חנם", "והשואל", "תני", "ממונא", "דאתא", "לידיה", "בהיתירא", "וקתני", "ממונא", "דאתא", "לידיה", "באיסורא"]

def words : List String := paragraph15 ++ paragraph16
abbrev teacher := «rabbi-chiyya»
abbrev classify (separate lawful concealed : Bool) := (separate && lawful, concealed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 11).take 2 = ["ורבי", "חייא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 5 = ["גנב", "וגזלן", "דממונא", "הוא", "ליתני"] ∧
     (words.drop 5).take 6 = ["הא", "קתני", "ליה", "שומר", "חנם", "והשואל"]) ∧
    (classify false true c = classify false false c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l c m d : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 11).take 3 = ["ורבי", "חייא", "נמי"] ∧
     (words.drop 20).take 10 = ["תני", "ממונא", "דאתא", "לידיה", "בהיתירא", "וקתני", "ממונא", "דאתא", "לידיה", "באיסורא"]) ∧
    (teacher = «rabbi-chiyya» ∧ (classify true l c = classify true m d ↔ l = m ∧ c = d)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> cases m <;> cases d <;> decide

end Talmud.HiyyasDistinctionByInitialPossession
