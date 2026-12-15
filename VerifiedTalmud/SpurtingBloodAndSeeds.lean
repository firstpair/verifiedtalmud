import VerifiedTalmud.Catalog
/-! 36a:1–2. One might think their blood requires burial, since their fleece and labour are forbidden; the verse teaches otherwise. The first flag is that benefit is forbidden; the second that the verse excludes it. “The blood of the slain” renders seeds susceptible, excluding blood that spurts out. The first flag is blood of slaughter; the second that it spurts. -/
namespace Talmud.SpurtingBloodAndSeeds
open Catalog

def paragraph1 : List String := ["ס\"ד", "אמינא", "הואיל", "ואסירי", "בגיזה", "ועבודה", "דמן", "לבעי", "קבורה", "קמשמע", "לן"]
def paragraph2 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "(במדבר", "כג,", "כד)", "ודם", "חללים", "ישתה", "פרט", "לדם", "קילוח", "שאינו", "מכשיר", "את", "הזרעים"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsBurial (forbiddenBenefit verseExcludes : Bool) : Bool := forbiddenBenefit && !verseExcludes
abbrev rendersSusceptible (killBlood spurt : Bool) : Bool := killBlood && !spurt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 14).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 7 = ["הואיל", "ואסירי", "בגיזה", "ועבודה", "דמן", "לבעי", "קבורה"]) ∧
    (needsBurial true false = true ∧ needsBurial b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 7 = ["פרט", "לדם", "קילוח", "שאינו", "מכשיר", "את", "הזרעים"]) ∧
    (rendersSusceptible true false = true ∧ rendersSusceptible k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SpurtingBloodAndSeeds
