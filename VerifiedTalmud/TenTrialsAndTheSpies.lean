import VerifiedTalmud.Catalog
/-! 15a:10–11. The verse counts ten trials; nine came before and the spies’ report, marked by “this” (זה), was the tenth, on which the decree was sealed. ר"ל is Reish Lakish, as the English has it. The first flag marks slander of wood and stones (the Land), the second slander of a person; if the first was punished so severely, all the more the second. -/
namespace Talmud.TenTrialsAndTheSpies
open Catalog

def paragraph10 : List String := ["אמר", "ר\"ל", "אמר", "קרא", "וינסו", "אותי", "זה", "עשר", "פעמים", "על", "זה", "נתחתם", "גזר", "דין:"]
def paragraph11 : List String := ["תניא", "א\"ר", "אלעזר", "בן", "פרטא", "בוא", "וראה", "כמה", "גדול", "כח", "של", "לשון", "הרע", "מנלן", "ממרגלים", "ומה", "המוציא", "שם", "רע", "על", "עצים", "ואבנים", "כך", "המוציא", "שם", "רע", "על", "חבירו", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph10 ++ paragraph11
abbrev trialsCounted (beforeSpies spies : Nat) := beforeSpies + spies
abbrev slanderPunished (aboutWoodAndStones aboutPerson : Bool) := aboutWoodAndStones || aboutPerson

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["אמר", "ר\"ל"]) else
  if p = «rabbi-elazar-b-parta» then decide ((words.drop 15).take 4 = ["א\"ר", "אלעזר", "בן", "פרטא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-parta» = true ∧
     (words.drop 4).take 5 = ["וינסו", "אותי", "זה", "עשר", "פעמים"]) ∧
    (a = 9 → b = 1 → trialsCounted a b = 10) := by
  refine ⟨by decide, ?_⟩
  unfold trialsCounted
  omega

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-parta» = true ∧
     (words.drop 29).take 7 = ["ומה", "המוציא", "שם", "רע", "על", "עצים", "ואבנים"]) ∧
    (slanderPunished w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TenTrialsAndTheSpies
