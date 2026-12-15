import VerifiedTalmud.Catalog
/-! 60a:10–11. Use two possible scopes for the clause. The first repetition is explained by parallel phrasing. True for wearing denotes the wearer at discovery. The aligned conclusion includes both women. -/
namespace Talmud.WhyRepeatThereforeForTheStain
open Catalog

def paragraph10 : List String := ["לפיכך", "דרשב\"ג", "למה", "לי", "משום", "דרבי"]
def paragraph11 : List String := ["לפיכך", "דרבי", "למה", "לי", "מהו", "דתימא", "ההיא", "דאשתכח", "כתם", "גבה", "תתקלקל", "אידך", "לא", "תתקלקל", "קמשמע", "לן"]

def words : List String := paragraph10 ++ paragraph11
abbrev affected (both wearing : Bool) := both || wearing

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["דרשב\"ג"]) else
  if p = «rabi» then decide ((words.drop 5).take 1 = ["דרבי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["לפיכך", "דרשב\"ג", "למה", "לי", "משום", "דרבי"]) ∧
    (affected true w = affected false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 12).take 10 = ["ההיא", "דאשתכח", "כתם", "גבה", "תתקלקל", "אידך", "לא", "תתקלקל", "קמשמע", "לן"]) ∧
    ((affected true w = true ∧ affected false w = false) ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WhyRepeatThereforeForTheStain
