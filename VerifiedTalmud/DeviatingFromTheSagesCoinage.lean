import VerifiedTalmud.Catalog
/-! 5b:17–19. The first flag marks Rabbi Meir’s view, the second a deviation from the formula the Sages coined. For the Rabbis the child is not a mamzer; the agent gives the bill again before two witnesses with the declaration. He follows his principle, reported from Ulla: whoever deviates from the Sages’ formula in bills of divorce, the second husband must divorce her and the child is a mamzer. The reporter is written רב המנונא and is not named, since the catalog has two of that name. -/
namespace Talmud.DeviatingFromTheSagesCoinage
open Catalog

def paragraph17 : List String := ["וחכ\"א", "אין", "הולד", "ממזר", "כיצד", "יעשה", "יטלנו", "הימנה", "ויחזור", "ויתננו", "לה", "בפני", "שנים", "ויאמר", "בפני", "נכתב", "ובפני", "נחתם"]
def paragraph18 : List String := ["ור\"מ", "משום", "דלא", "אמר", "בפני", "נכתב", "ובפני", "נחתם", "יוציא", "והולד", "ממזר"]
def paragraph19 : List String := ["אין", "ר\"מ", "לטעמיה", "דאמר", "רב", "המנונא", "משמיה", "דעולא", "אומר", "היה", "ר\"מ", "כל", "המשנה", "ממטבע", "שטבעו", "חכמים", "בגיטין", "יוציא", "והולד", "ממזר"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev mamzer (byMeir deviated : Bool) := byMeir && deviated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 37).take 3 = ["אומר", "היה", "ר\"מ"]) else
  if p = «ulla» then decide ((words.drop 35).take 2 = ["משמיה", "דעולא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 1).take 5 = ["אין", "הולד", "ממזר", "כיצד", "יעשה"]) ∧
    (mamzer false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 40).take 6 = ["כל", "המשנה", "ממטבע", "שטבעו", "חכמים", "בגיטין"]) ∧
    (mamzer true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeviatingFromTheSagesCoinage
