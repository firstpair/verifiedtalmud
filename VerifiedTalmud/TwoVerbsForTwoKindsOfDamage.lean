import VerifiedTalmud.Catalog
/-! 2b:19–20. The baraita pairs sending forth with the explicit foot in Isaiah. Match the two Exodus verbs by the distinct cue words in their supporting verses. Read the Kings quotation through the first words of the next side. The cited comparison supplies the cue for consuming. Within these two categories it picks out the other verb uniquely. -/
namespace Talmud.TwoVerbsForTwoKindsOfDamage
open Catalog

def paragraph19 : List String := ["שן", "ורגל", "היכא", "כתיבי", "דתניא", "(שמות", "כב,", "ד)", "ושלח", "זה", "הרגל", "וכן", "הוא", "אומר", "(ישעיהו", "לב,", "כ)", "משלחי", "רגל", "השור", "והחמור"]
def paragraph20 : List String := ["ובער", "זו", "השן", "וכן", "הוא", "אומר", "(מלכים", "א", "יד,", "י)", "כאשר", "יבער"]

def words : List String := paragraph19 ++ paragraph20
def context2bp19 : List String := ["שן", "ורגל", "היכא", "כתיבי", "דתניא", "(שמות", "כב,", "ד)", "ושלח", "זה", "הרגל", "וכן", "הוא", "אומר", "(ישעיהו", "לב,", "כ)", "משלחי", "רגל", "השור", "והחמור"]
def context3ap1 : List String := ["הגלל", "עד", "תומו"]
inductive Damage where
  | foot | tooth
  deriving DecidableEq
def verseCue : Damage → String
  | .foot => "ושלח"
  | .tooth => "ובער"
def parallelCue : Damage → String
  | .foot => "רגל"
  | .tooth => "הגלל"
def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((context2bp19.drop 14).take 3 = ["(ישעיהו", "לב,", "כ)"]) else
  false

theorem textualCase (d : Damage) :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 4 = ["שן", "ורגל", "היכא", "כתיבי"] ∧
     (words.drop 8).take 3 = ["ושלח", "זה", "הרגל"] ∧
     (words.drop 17).take 4 = ["משלחי", "רגל", "השור", "והחמור"]) ∧
    (verseCue d = "ושלח" ↔ parallelCue d = "רגל") := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Damage) :
    ((words.drop 21).take 3 = ["ובער", "זו", "השן"] ∧
     (words.drop 31).take 2 = ["כאשר", "יבער"]) ∧
    (((context3ap1.drop 0).take 3 = ["הגלל", "עד", "תומו"]) ∧ ((verseCue d = "ובער" ↔ d = .tooth) ∧ (parallelCue d = "הגלל" ↔ d ≠ .foot))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoVerbsForTwoKindsOfDamage
