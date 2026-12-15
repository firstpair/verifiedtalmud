import VerifiedTalmud.Catalog
/-! 11b:7–9. Hold the other conditions of the vow fixed. Naming the later stage selects permitted meat in either account. The demonstrative comparison leaves the stage unspecified. Rava introduces evidence, and this model leaves its force undecided. -/
namespace Talmud.RamiAsksWhichStatusIsInvoked
open Catalog

def paragraph7 : List String := ["טהור", "וטמא", "נותר", "ופיגול", "אסור:", "בעי", "רמי", "בר", "חמא", "הרי", "עלי", "כבשר", "זבחי", "שלמים", "לאחר", "זריקת", "דמים", "מהו"]
def paragraph8 : List String := ["אי", "דקאמר", "בהדין", "לישנא", "בהיתרא", "קא", "מתפיס", "אלא", "כגון", "דמחית", "בשר", "זבחי", "שלמים", "ומחית", "דהיתרא", "גביה", "ואמר", "זה", "כזה", "מאי", "בעיקרו", "קא", "מתפיס", "או", "בהיתרא", "קא", "מתפיס"]
def paragraph9 : List String := ["אמר", "רבא", "תא", "שמע", "נותר", "ופיגול"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev binds (explicitAfter original : Bool) := !explicitAfter && original

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 6).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 46).take 1 = ["רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 8 = ["הרי", "עלי", "כבשר", "זבחי", "שלמים", "לאחר", "זריקת", "דמים"] ∧
     (words.drop 18).take 7 = ["אי", "דקאמר", "בהדין", "לישנא", "בהיתרא", "קא", "מתפיס"]) ∧
    (binds true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (e : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 11 = ["ואמר", "זה", "כזה", "מאי", "בעיקרו", "קא", "מתפיס", "או", "בהיתרא", "קא", "מתפיס"] ∧
     (words.drop 45).take 6 = ["אמר", "רבא", "תא", "שמע", "נותר", "ופיגול"]) ∧
    (binds e true ≠ binds e false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RamiAsksWhichStatusIsInvoked
